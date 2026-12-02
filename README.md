# The nineteen-point case of Wiesner's powerset partition game

[中文证明](中文证明.md) · [English proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [C++ verifier](verify.cpp) · [Certificate](certificate.txt)

## Problem Statement

Partition all nonempty subsets of a finite nonempty set into $m$ nonempty blocks. The first point can be chosen freely. A block is active if one of its members meets the chosen set. A later move chooses a point from a member of an active block that avoids the chosen set. Wiesner asks whether some play activates at least $\lceil m/2\rceil$ blocks. [MathOverflow 455120](https://mathoverflow.net/questions/455120)

## Main Result

The conjecture holds on nineteen points for every block count. Together with earlier results it holds on every nonempty ground set through nineteen points. The certificate checks 4,905 types of three-terminal covers and 649,761 combinations of type and block count after the capacity screen. [Eighteen-point proof and certificate](https://github.com/Thaumy810975/powerset-partition-game-eighteen/tree/72feb5c69e85a2730ff9a539d35d32009e19a4d5)

## How to Verify

```sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify
```

Compare the output with [certificate.txt](certificate.txt). The final line is `PASS: all remaining nineteen-point cases.` Build the English PDF with `tectonic proof.tex`.

## Proof Overview

The lower bound on available move witnesses constrains how much two reachable prefixes can collectively activate. This forces larger intersections among their residual point sets. The complete intersection theorem turns the minimum intersection size into an upper bound on the number of possible residuals. The refined count excludes the remaining 185,256 combinations. [Ahlswede and Khachatrian](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf)

## AI Assistance Disclosure

Zhang Weizhi (Capital Medical University) initiated and directed the investigation. OpenAI Codex developed the proof, adapted and ran the verifier, and drafted the materials. Independent human review has not been recorded.

The code is under the [MIT License](LICENSE). The notes, PDF, and certificate are under [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
