# Unified Primorial Convex-Hull Theory (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1%20%7C%20v4.37.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-zero%20sorry-brightgreen)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

Formally verified in Lean 4 / Mathlib (**22 exported theorems** across 3 modules) with **zero `sorry`**, **zero warnings**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`), tested on both Lean `v4.33.1` and Lean `v4.37.0-rc2`.

## Overview

A single separated-convexity principle (`separated_convex_sum_le`) together with the **Two-Curve Pinch** proves that primorials $P_r = \prod_{i=1}^r p_i$ are the exact convex-hull vertices across **five** distinct arithmetic planes:

| Plane | Convex Generator $g(t)$ | Master Primorial Hull Inequality | Concrete Sharp Facets Proved |
|---|---|---|---|
| $(J_k/n^k,\; \psi_k/n^k)$ | $\ln\cosh t$ | $2 \le \dfrac{J_k(n)/n^k}{J_k(P_r)/P_r^k} + \dfrac{\psi_k(n)/n^k}{\psi_k(P_r)/P_r^k}$ | $4n \le 6\varphi + \sigma_1$, $24n \le 45\varphi + 5\sigma_1$, $15n^2 \le 10\varphi\sigma_1 + 6\sigma_2$, $100n^2 \le 75\varphi\sigma_1 + 36\sigma_2$, unitary $(\varphi^*, \sigma^*)$ |
| $(n'/n,\; \varphi/n)$ | $-\ln(1 - t) - t$ | $1 + \dfrac{P_r'}{P_r} \le \dfrac{n'}{n} + \dfrac{\varphi(n)/n}{\varphi(P_r)/P_r}$ | $n \le n' + \varphi$, $3n \le 2n' + 4\varphi$, $11n \le 6n' + 18\varphi$ |
| $(L_k(n),\; \psi_k/n^k)$ | $t - \ln(1 + t)$ | $1 + L_k(n) - L_k(P_r) \le \dfrac{\psi_k(n)/n^k}{\psi_k(P_r)/P_r^k}$ | Arbitrary $k \ge 1$, $L_k(n) = \sum_{p\mid n} p^{-k}$ |
| Upper $(\varphi/n,\; n/\psi)$ | $t - \ln(2 - e^{-t})$ | $(q^k + 1)\dfrac{n^k/\psi_k(n)}{P_r^k/\psi_k(P_r)} \le 1 + q^k\dfrac{J_k(n)/n^k}{J_k(P_r)/P_r^k}$ | $3n^2 \le \sigma_1(n + 2\varphi)$, $6n^2 \le \sigma_1(n + 6\varphi)$, $12n^2 \le \sigma_1(n + 15\varphi)$ |
| Upper $(\psi_k/n^k,\; \psi_{2k}/n^{2k})$ | $\ln(1 + (e^t - 1)^2)$ | $q^k\dfrac{\psi_{2k}(n)/n^{2k}}{\psi_{2k}(P_r)/P_r^{2k}} \le (q^k - 1) + \dfrac{\psi_k(n)/n^k}{\psi_k(P_r)/P_r^k}$ | Arbitrary $k \ge 1$ |

## Visualizations

![sigma_1(n)/n against phi(n)/n for n <= 5000 with primorial facets 4 = 6x + y and 24 = 45x + 5y](figures/hull-phi-sigma.svg)
*$\sigma_1(n)/n$ against $\varphi(n)/n$ for $n \le 5000$. Every point lies on or above both primorial facet lines $4n \le 6\varphi(n) + \sigma_1(n)$ (tight at $P_2 = 6$) and $24n \le 45\varphi(n) + 5\sigma_1(n)$ (tight at $P_3 = 30$).*

![phi(n)/n against arithmetic logarithmic derivative n'/n for n <= 5000 with facet 11 = 6x + 18y](figures/hull-deriv-phi.svg)
*Second plane: $\varphi(n)/n$ against $n'/n$ for $n \le 5000$. Every point lies on or above the sharp primorial facet $11n \le 6n' + 18\varphi(n)$.*

## Modules

- [`PrimorialConvexHulls/EulerAndUnitary.lean`](PrimorialConvexHulls/EulerAndUnitary.lean) — Master Euler-product hull (`primorial_convex_hull_euler_prod`), linear $(\varphi, \psi, \sigma_1)$, quadratic $(\varphi\sigma_1, \sigma_2)$, and unitary $(\varphi^*, \sigma^*)$ hulls.
- [`PrimorialConvexHulls/ArithmeticDerivative.lean`](PrimorialConvexHulls/ArithmeticDerivative.lean) — Arithmetic-derivative primorial convex hull (`arithDeriv_primorial_convex_hull_ratio`) and sharp facets.
- [`PrimorialConvexHulls/SeparatedAndPinch.lean`](PrimorialConvexHulls/SeparatedAndPinch.lean) — Master abstract separated-convexity theorem (`separated_convex_sum_le`), $(L_k, \psi_k)$ hull, and Two-Curve Pinch upper hulls (`primorial_upper_hull_inv_psi_euler`, `primorial_upper_hull_psi2k_euler`).

## Verification

```bash
lake exe cache get
lake build PrimorialConvexHulls
lake env lean Audit.lean
```

## License

Copyright 2026 **Superexponential AI Labs**. Licensed under the [Apache License, Version 2.0](LICENSE).
