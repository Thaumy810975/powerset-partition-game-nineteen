#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
constexpr int n = 19;
constexpr int subset_count = 1 << n;
constexpr int ground = subset_count - 1;
constexpr int first_m = 13;
constexpr int last_m = 1021;
constexpr int max_label = 8;
constexpr int max_cap = (last_m - 1) / 2 - 4;
using Counts = std::array<int, max_label>;
using Types = std::array<int, n>;
using Caps = std::array<int, 3>;
using DepthCounts = std::array<Counts, n + 1>;
using Gains = std::array<std::array<int, max_cap + 1>, max_label>;
using Cumulative = std::array<std::array<int, n + 1>, n + 1>;

int size(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int index_of_point(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }
int failure_score(int m) { return (m - 1) / 2; }
int useful_prefix(int m) { return n + 1 - std::bit_width(static_cast<unsigned>(m/2 + 1)); }

void require(bool condition, std::string_view message) {
    if (!condition) throw std::runtime_error(std::string(message));
}

Cumulative cumulative_binomial() {
    Cumulative choose{}, cumulative{};
    for (int x = 0; x <= n; ++x) {
        choose[x][0] = 1;
        for (int y = 1; y <= x; ++y) choose[x][y] = choose[x - 1][y - 1] + choose[x - 1][y];
        std::partial_sum(choose[x].begin(), choose[x].end(), cumulative[x].begin());
    }
    return cumulative;
}

int number_at_size(const Cumulative& binomial, int points, int s) {
    return binomial[points][s] - (s == 0 ? 0 : binomial[points][s - 1]);
}

// Erdos--Ko--Rado bound for residuals of reachable prefixes.
int intersecting_residual_limit(int s, const Cumulative& binomial) {
    return 2*s > n ? number_at_size(binomial, n, s) : number_at_size(binomial, n-1, s-1);
}

std::array<int, n> intersecting_trace_bounds(std::array<int, n> exact,
                                             const Cumulative& binomial) {
    for (int d = 0; d <= n - 5; ++d) {
        exact[d] = std::min(exact[d], (d + 1) * intersecting_residual_limit(n - d - 1, binomial));
    }
    std::partial_sum(exact.begin(), exact.end(), exact.begin());
    return exact;
}

// The Ahlswede--Khachatrian maximum for uniform t-intersecting families.
int intersection_family_limit(int s, int t, const Cumulative& binomial) {
    if (t == 1) return intersecting_residual_limit(s, binomial);
    if (t > s) return 0;
    static const auto maxima = [&] {
        Cumulative limits{};
        for (int width = 2; width <= n; ++width) {
            for (int common = 2; common <= width; ++common) {
                for (int i = 0; common + 2*i <= n; ++i) {
                    int core = common + 2*i;
                    int count = 0;
                    for (int j = common+i; j <= std::min(width, core); ++j) {
                        if (width-j <= n-core) {
                            count += number_at_size(binomial, core, j)
                                   * number_at_size(binomial, n-core, width-j);
                        }
                    }
                    limits[width][common] = std::max(limits[width][common], count);
                }
            }
        }
        return limits;
    }();
    return maxima[s][t];
}

struct Profile {
    const Types& types;
    int q;
    int label_mask;
    int base_score;
    Counts terminal_union{}, universe{}, count{}, baseline{};
    std::array<Counts, n + 1> distance_counts{};
    std::vector<int> signature;
    int total_baseline = 0;
    int largest_terminal = 0;

    Profile(const Types& point_types, int q_) : types(point_types), q(q_),
        label_mask((1 << q) - 1), base_score(1 << (q - 1)) {
        for (int x = 0; x < n; ++x) universe[types[x]] |= 1 << x;
        for (int bit = 1; bit <= label_mask; bit <<= 1) {
            for (int label = 0; label <= label_mask; ++label) if (label & bit) {
                universe[label] |= universe[label ^ bit];
            }
        }
        for (int label = 1; label <= label_mask; ++label) terminal_union[label] = ground ^ universe[label ^ label_mask];
        for (int i = 0; i < q; ++i) largest_terminal = std::max(largest_terminal, size(terminal_union[1 << i]));
        if (largest_terminal >= useful_prefix(std::max(label_mask, first_m))) return;
        for (int label = 0; label <= label_mask; ++label) {
            int v = size(universe[label]);
            count[label] = 1 << v;
            baseline[label] = v == 0 ? 0 : v << (v - 1);
        }
        for (int bit = 1; bit <= label_mask; bit <<= 1) {
            for (int label = 0; label <= label_mask; ++label) if (label & bit) {
                count[label] -= count[label ^ bit];
                baseline[label] -= baseline[label ^ bit];
            }
        }
        for (int label = 1; label <= label_mask; ++label) {
            baseline[label] = size(universe[label]) * count[label] - baseline[label];
            total_baseline += baseline[label];
        }
    }

    // Invert the Boolean zeta transform of subset counts by cardinality.
    void set_size_histogram(const Cumulative& binomial) {
        std::array<std::array<int, n + 1>, max_label> size_counts{};
        for (int label = 0; label <= label_mask; ++label) {
            int v = size(universe[label]);
            size_counts[label][0] = 1;
            for (int j = 1; j <= v; ++j) size_counts[label][j] = binomial[v][j] - binomial[v][j - 1];
        }
        for (int bit = 1; bit <= label_mask; bit <<= 1) {
            for (int label = 0; label <= label_mask; ++label) if (label & bit) {
                for (int j = 0; j <= n; ++j) size_counts[label][j] -= size_counts[label ^ bit][j];
            }
        }
        for (int label = 1; label <= label_mask; ++label) {
            int v = size(universe[label]);
            for (int j = 1; j <= v; ++j) distance_counts[v-j][label] = size_counts[label][j];
        }
    }

    void calculate_signatures() {
        signature.resize(subset_count);
        for (int set = 1; set < subset_count; ++set) {
            signature[set] = signature[set & (set - 1)] | types[index_of_point(set)];
        }
    }

    int slack(int m) const {
        return q * failure_score(m) - m - (q - 2) * base_score - 1;
    }

    std::vector<int> possible_block_counts() const {
        if (largest_terminal >= useful_prefix(std::max(label_mask, first_m))) return {};
        using SlotCounts = std::array<int, 15>;
        std::array<SlotCounts, max_cap + 1> frequency{}, slots{};
        int largest_cap = failure_score(last_m) - base_score;
        SlotCounts at_least{};
        for (int label = 1; label <= label_mask; ++label) {
            int limit = std::min(count[label] - 1, largest_cap);
            ++frequency[limit][0];
            ++at_least[0];
            ++frequency[limit][q + size(label)];
            ++at_least[q + size(label)];
            for (int i = 0; i < q; ++i) {
                if ((label & (1 << i)) == 0) {
                    ++frequency[limit][i + 1];
                    ++at_least[i + 1];
                }
            }
        }
        for (int cap = 0; cap <= largest_cap; ++cap) {
            for (int i = 0; i <= 2*q; ++i) {
                if (cap > 0) slots[cap][i] = slots[cap - 1][i] + at_least[i];
                at_least[i] -= frequency[cap][i];
            }
        }
        std::vector<int> possible;
        for (int m = first_m; m <= last_m; ++m) {
            if (m < label_mask || slack(m) < 0 || largest_terminal >= useful_prefix(m)) continue;
            int cap = failure_score(m) - base_score;
            if (cap < 0) continue;
            int extra = m - label_mask;
            if (slots[cap][0] >= extra &&
                std::all_of(slots[cap].begin() + 1, slots[cap].begin() + q + 1,
                            [&](int outside) { return outside + cap >= extra; })) {
                int need = extra;
                int minimum_rank_cost = 0;
                for (int rank = 1; rank <= q && need > 0; ++rank) {
                    int take = std::min(need, slots[cap][q+rank]);
                    need -= take;
                    minimum_rank_cost += (rank - 1) * take;
                }
                if (need == 0 && minimum_rank_cost <= slack(m)) possible.push_back(m);
            }
        }
        return possible;
    }

    // Bounds on the number of pairs (x, T) for |T| at most 5 through 9.
    std::array<int, n> small_traces(const Cumulative& binomial) const {
        std::array<int, n> bounds{};
        for (int x = 0; x < n; ++x) {
            for (int labels = types[x];; labels = (labels - 1) & types[x]) {
                int forced = size(terminal_union[labels] & ~(1 << x));
                int sign = size(labels) % 2 == 0 ? 1 : -1;
                for (int d = forced; d <= n - 5; ++d) {
                    bounds[d] += sign * number_at_size(binomial, n - 1 - forced, d - forced);
                }
                if (labels == 0) break;
            }
        }
        return intersecting_trace_bounds(bounds, binomial);
    }

    Counts single_block_saving(DepthCounts& depth_best) const {
        Counts max_saving{};
        for (int set = 1; set < subset_count; ++set) {
            int label = signature[set];
            int distance = size(universe[label] ^ set);
            if (distance == 0) continue;
            int supported = 0;
            for (int sub = label; ; sub = (sub - 1) & label) {
                int term = 1 << size(set & universe[sub]);
                supported += size(label ^ sub) % 2 == 0 ? term : -term;
                if (sub == 0) break;
            }
            max_saving[label] = std::max(max_saving[label], distance * supported);
            depth_best[distance][label] = std::max(depth_best[distance][label], supported);
        }
        return max_saving;
    }

    Gains gains(int cap, const Counts* single) const {
        Gains result{};
        for (int label = 1; label <= label_mask; ++label) {
            for (int e = 1; e <= std::min(count[label] - 1, cap); ++e) {
                int remaining_cost = 0;
                int close = 0;
                for (int distance = 0; distance < n; ++distance) {
                    close += distance_counts[distance][label];
                    remaining_cost += std::max(0, count[label] - (e + 1) * close);
                }
                int savings = baseline[label] - remaining_cost;
                result[label][e] = single == nullptr ? savings : std::min(savings, e * (*single)[label]);
            }
        }
        return result;
    }


};

struct Marginal {
    int label;
    int value;
};

std::vector<Marginal> marginal_savings(const Profile& profile, const Gains& gains, int cap, int budget) {
    std::vector<Marginal> values;
    for (int label = 1; label <= profile.label_mask; ++label) {
        int rank = size(label) - 1;
        int limit = std::min(profile.count[label] - 1, cap);
        if (rank != 0) limit = std::min(limit, budget / rank);
        for (int e = 1; e <= limit; ++e) {
            values.push_back({label, gains[label][e] - gains[label][e - 1]});
        }
    }
    return values;
}

std::vector<int> positive_marginal_sums(const Profile& profile, const Gains& gains, int m) {
    int cap = failure_score(m) - profile.base_score;
    auto marginals = marginal_savings(profile, gains, cap, profile.slack(m));
    std::vector<int> values;
    values.reserve(marginals.size() + 1);
    for (const auto& entry : marginals) {
        if (entry.value > 0) values.push_back(entry.value);
    }
    std::sort(values.begin(), values.end(), std::greater<int>());
    values.insert(values.begin(), 0);
    std::partial_sum(values.begin(), values.end(), values.begin());
    return values;
}

// All but 2t-m+2^j-1 blocks are inactive in at least one of two
// prefixes whose residuals of size r share j points.
int required_intersection(int baseline, int m, int r, int ceiling,
                          const std::vector<int>& savings) {
    const int inactive_saving = 2 * (n * ((1 << r) - 1) - r * (1 << (r - 1)));
    for (int j = 1; j <= r; ++j) {
        const int active_in_both = 2*failure_score(m) - m + (1 << j) - 1;
        if (active_in_both < 0) continue;
        const int active_saving = savings[std::min(active_in_both, int(savings.size()) - 1)];
        if (baseline - active_saving - inactive_saving <= ceiling) return j;
    }
    return r + 1;
}

int tighten_trace_layers(int baseline, const Cumulative& binomial,
                         const std::array<int, n>& traces, int m, int ceiling,
                         int top_layer, const std::vector<int>& savings) {
    for (int pass = 0; pass < 4; ++pass) {
        int bound = top_layer;
        for (int d = 0; d <= useful_prefix(m) - 4; ++d) {
            const int r = n - d - 1;
            const int meet = required_intersection(baseline, m, r, ceiling, savings);
            const int layer = traces[d] - (d == 0 ? 0 : traces[d - 1]);
            bound += std::min(layer, (d+1)*intersection_family_limit(r, meet, binomial));
        }
        if (bound >= ceiling) break;
        ceiling = bound;
    }
    return ceiling;
}

void screen_window(const Profile& profile, const Gains& gains, const std::array<int, n>& traces,
            std::vector<int>& pending) {
    int cap = failure_score(pending.back()) - profile.base_score;
    int budget=0;
    for(int m:pending)budget=std::max(budget,profile.slack(m));
    auto marginals = marginal_savings(profile, gains, cap,budget);
    std::erase_if(pending,[&](int m){return m-profile.label_mask>int(marginals.size());});
    std::vector<int> values(marginals.size());
    for (int price : {0, 160, 320, 80, 480, 40, 20, 120, 200, 280, 360, 640, 800, 1050}) {
        if (pending.empty()) break;
        for (std::size_t j = 0; j < values.size(); ++j) {
            values[j] = marginals[j].value - price * (size(marginals[j].label) - 1);
        }
        int limit = pending.back() - profile.label_mask;
        require(limit <= static_cast<int>(values.size()), "insufficient marginal slots");
        if (limit < static_cast<int>(values.size())) {
            std::nth_element(values.begin(), values.begin() + limit, values.end(), std::greater<int>());
        }
        std::sort(values.begin(), values.begin() + limit, std::greater<int>());
        std::array<int, last_m + 1> prefix{};
        std::partial_sum(values.begin(), values.begin() + limit, prefix.begin() + 1);
        std::erase_if(pending, [&](int m) {
            int upper = prefix[m - profile.label_mask] + price * profile.slack(m);
            return profile.total_baseline - upper > traces[useful_prefix(m) - 3];
        });
    }
}

void screen(const Profile& profile, const Gains& gains, const std::array<int, n>& traces,
            std::vector<int>& pending) {
    std::array<std::vector<int>,last_m/16+1> windows;
    for(int m:pending)windows[m/16].push_back(m);
    pending.clear();
    for(auto& window:windows)if(!window.empty()){
        screen_window(profile,gains,traces,window);
        pending.insert(pending.end(),window.begin(),window.end());
    }
}

int price_bound(const std::vector<Marginal>& marginals, const Caps& prices,
                int q, int cap, int extra) {
    Counts charge{};
    for (int label = 1; label < (1 << q); ++label) {
        charge[label] = charge[label & (label - 1)] + prices[index_of_point(label)];
    }
    std::vector<int> values;
    values.reserve(marginals.size());
    for (auto entry : marginals) values.push_back(entry.value - charge[entry.label]);
    require(extra <= static_cast<int>(values.size()), "insufficient slots for label prices");
    if (extra < static_cast<int>(values.size())) {
        std::nth_element(values.begin(), values.begin() + extra, values.end(), std::greater<int>());
    }
    int budget = cap * std::accumulate(prices.begin(), prices.begin() + q, 0);
    return std::accumulate(values.begin(), values.begin() + extra, budget);
}

int adjusted_savings(const Profile& profile, const Gains& gains, int m, int target) {
    int cap = failure_score(m) - profile.base_score;
    int extra = m - profile.label_mask;
    auto marginals = marginal_savings(profile, gains, cap, profile.slack(m));
    if(extra>int(marginals.size()))return -100000000;
    Caps prices{};
    int best = price_bound(marginals, prices, profile.q, cap, extra);
    // Any nonnegative vector gives a valid upper bound at each evaluation.
    for (int step : {128, 64, 32, 16, 8, 4, 2, 1}) {
        for (int sweep = 0; sweep < 4 && best >= target; ++sweep) {
            bool improved = false;
            for (int label = 0; label < profile.q; ++label) {
                auto trial = prices;
                trial[label] += step;
                int upper = price_bound(marginals, trial, profile.q, cap, extra);
                if (upper >= best && prices[label] >= step) {
                    trial[label] = prices[label] - step;
                    upper = price_bound(marginals, trial, profile.q, cap, extra);
                }
                if (upper < best) {
                    prices = trial;
                    best = upper;
                    improved = true;
                }
            }
            if (!improved) break;
        }
    }
    return best;
}


constexpr int harris_scale = 1 << 20;

using Association = std::array<std::array<int, n + 1>, max_cap + 1>;

Association harris_table() {
    Association score{};
    for (int e = 1; e <= max_cap; ++e) {
        for (int distance = 1; distance <= n; ++distance) {
            std::int64_t denominator = std::int64_t{1} << distance;
            std::int64_t numerator = (denominator - 1) * score[e - 1][distance]
                                     + distance * harris_scale;
            int rounded = static_cast<int>((numerator + denominator - 1) / denominator);
            score[e][distance] = std::max(score[e][distance - 1], rounded);
        }
    }
    return score;
}

void sharpen_with_association(const Profile& profile, Gains& gains, int cap, const DepthCounts* depth) {
    static const auto scores = harris_table();
    for (int label = 1; label <= profile.label_mask; ++label) {
        int v = size(profile.universe[label]);
        int members = profile.count[label];
        for (int e = 1; e <= std::min(members - 1, cap); ++e) {
            auto bound = static_cast<int>(std::int64_t{members} * scores[e][v] / harris_scale);
            if (depth != nullptr) {
                std::int64_t best = 0;
                for (int d=1; d < v; ++d) {
                    int supported=(*depth)[d][label];
                    if (supported == 0) continue;
                    auto score = std::int64_t{supported} * d * harris_scale
                                 + std::int64_t{members - supported} * scores[e-1][d];
                    best = std::max(best, score);
                }
                bound = std::min(bound, static_cast<int>(best / harris_scale));
            }
            gains[label][e] = std::min(gains[label][e], bound);
        }
    }
}

struct Totals {
    std::uint64_t profiles = 0;
    std::uint64_t admissible = 0;
    std::uint64_t intersection_rejections = 0;
    std::uint64_t unrefined_price_rejections = 0;
};

void check_profile(const Types& types, const Cumulative& binomial, Totals& totals) {
    ++totals.profiles;
    Profile profile(types, 3);
    auto pending = profile.possible_block_counts();
    totals.admissible += pending.size();
    if (pending.empty()) return;
    auto traces = profile.small_traces(binomial);
    profile.set_size_histogram(binomial);
    int cap = failure_score(pending.back()) - profile.base_score;
    auto gains = profile.gains(cap, nullptr);
    sharpen_with_association(profile, gains, cap, nullptr);
    screen(profile, gains, traces, pending);
    if (pending.empty()) return;
    profile.calculate_signatures();
    DepthCounts depth_best{};
    auto single = profile.single_block_saving(depth_best);
    gains = profile.gains(cap, &single);
    sharpen_with_association(profile, gains, cap, &depth_best);
    screen(profile, gains, traces, pending);
    if(pending.empty())return;
    auto before=pending.size();
    std::erase_if(pending,[&](int m){
       int target=profile.total_baseline-traces[useful_prefix(m)-3];
       return adjusted_savings(profile,gains,m,target)<target;
    });
    totals.unrefined_price_rejections += before - pending.size();
    if(pending.empty())return;
    for (int m : pending) {
        const int prefix = useful_prefix(m);
        const int r = n - prefix + 1;
        const auto savings = positive_marginal_sums(profile, gains, m);
        int ceiling = std::min(traces[prefix-3], (n-1)*(1 << (n-2)));
        const int meet = required_intersection(profile.total_baseline, m, r, ceiling, savings);
        int top_layer = traces[prefix-3] - traces[prefix-4];
        top_layer = meet > r ? 0 : std::min(top_layer, (prefix-2)*intersection_family_limit(r+1, meet, binomial));
        ceiling = std::min(ceiling, traces[prefix-4] + top_layer);
        ceiling = tighten_trace_layers(profile.total_baseline, binomial, traces, m, ceiling, top_layer, savings);
        int target = profile.total_baseline - ceiling;
        if (adjusted_savings(profile, gains, m, target) >= target) {
            std::string representation;
            for (int type : types) representation += char('0' + type);
            throw std::runtime_error("Unresolved profile " + representation + " at " + std::to_string(m) + " blocks");
        }
        ++totals.intersection_rejections;
    }
}

std::vector<Counts> label_actions(int q) {
    Caps order{};
    std::iota(order.begin(), order.begin() + q, 0);
    std::vector<Counts> actions;
    do {
        Counts action{};
        for (int label = 1; label < (1 << q); ++label) {
            action[label] = action[label & (label - 1)] | (1 << order[index_of_point(label)]);
        }
        actions.push_back(action);
    } while (std::next_permutation(order.begin(), order.begin() + q));
    return actions;
}

std::uint64_t burnside(int q, int free, const std::vector<Counts>& actions) {
    std::uint64_t fixed_sum = 0;
    for (const auto& action : actions) {
        Counts visited{};
        std::array<std::uint64_t, n + 1> ways{};
        ways[0] = 1;
        for (int label = 1; label < (1 << q); ++label) {
            if (visited[label]) continue;
            int point = label;
            int length = 0;
            do {
                visited[point] = 1;
                ++length;
                point = action[point];
            } while (point != label);
            for (int degree = length; degree <= free; ++degree) ways[degree] += ways[degree - length];
        }
        fixed_sum += ways[free];
    }
    require(fixed_sum % actions.size() == 0, "nonintegral orbit count");
    return fixed_sum / actions.size();
}

// The six mandatory points are fixed. Test one representative of each
// orbit of the sorted free types under relabelling the three terminals.
void visit(Types& types, int at, int least, const std::vector<Counts>& actions,
           const Cumulative& binomial, Totals& totals) {
    constexpr int fixed = 6;
    if (at < n) {
        for (int type = least; type < max_label; ++type) {
            types[at] = type;
            visit(types, at + 1, type, actions, binomial, totals);
        }
        return;
    }
    for (const Counts& action : actions) {
        Types image = types;
        for (int j = fixed; j < n; ++j) image[j] = action[types[j]];
        std::sort(image.begin() + fixed, image.end());
        if (image < types) return;
    }
    check_profile(types, binomial, totals);
}

}  // namespace

int main() {
    try {
        const auto actions = label_actions(3);
        const auto binomial = cumulative_binomial();
        Types types{1, 1, 2, 2, 4, 4};
        Totals totals;
        visit(types, 6, 1, actions, binomial, totals);
        require(totals.profiles == burnside(3, n - 6, actions), "incomplete profiles");
        require(totals.profiles == 4905 && totals.admissible == 649761, "certificate count differs");
        std::cout << "Three terminals: " << totals.profiles << " profiles, "
                  << totals.admissible << " admissible pairs.\n"
                  << "Excluded by pairwise intersection bounds: " << totals.intersection_rejections << " pairs.\n"
                  << "Excluded earlier by label prices: "
                  << totals.unrefined_price_rejections << " pairs.\n"
                  << "PASS: all remaining nineteen-point cases.\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
