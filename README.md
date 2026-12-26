# Erdős Problem #699: Master Triangle-Binomial Divisibility & Three-Way Legendre Cancellation (`i = 29` and ALL `i ≥ 35`)

A standalone, pure-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`set_option` Lean `v4.36.0` formalization closing [Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős and Szekeres, 1978; Guy, *Unsolved Problems in Number Theory*, B31) and its strict strengthening (`p > i`, zero exceptions) across **`i = 29` and ALL `i ≥ 35`** via **Master Triangle-Binomial Divisibility** and **Joint Mod-$p^M$ Three-Way Legendre Cancellation**.

> **Honest Scope:** The full Erdős Problem #699 conjecture remains **open** and is not claimed here (small indices $i \in \{3, \ldots, 28, 30, 31, 32, 33, 34\}$ are not closed in this repository). Every theorem below compiles directly under Lean `v4.36.0` using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Two Clean Palomar Comparator Configurations (Zero Code Duplication)

This repository cleanly separates the **100% unconditional, PNT-free** closure (`i = 29` and `35 ≤ i ≤ 1799`) from the **full infinite-tail** closure (`i = 29` and ALL `i ≥ 35`, parametric on four classical published explicit Prime Number Theorem inequalities passed explicitly as theorem hypotheses):

### Entry 1 — Track 2A: 100% Unconditional Pure Stock-Mathlib (`comparator.json`, `Challenge.lean` / `Solution.lean`)

Zero external PNT hypotheses, zero custom definitions, imports only `Nat.Choose.Basic`, `Nat.GCD.Basic`, and `Nat.Prime.Basic`:

1. **`Erdos699.erdos_699.variants.of_29_or_35_to_1799`** *(Weak `p ≥ i`)*:
   For every $1 \le i < j \le \lfloor n / 2 \rfloor$ with **$i = 29$ or $35 \le i \le 1799$** (1,766 indices, no restriction on $j$ or $n$), there exists a prime $p \ge i$ dividing $\gcd\!\left(\binom{n}{i}, \binom{n}{j}\right)$.
2. **`Erdos699.erdos_szekeres_strengthening.variants.of_44_to_1799`** *(Strict `p > i`, zero exceptions)*:
   For every $1 \le i < j \le \lfloor n / 2 \rfloor$ with **$44 \le i \le 1799$ or $i \in \{35, 36, 38, 39, 40, 41, 42\}$** (1,763 indices), there exists a prime $p > i$ dividing $\gcd\!\left(\binom{n}{i}, \binom{n}{j}\right)$.

### Entry 2 — Track 2B: Full Infinite Tail `i = 29` and ALL `i ≥ 35` (`comparator-tail.json`, `ChallengeTail.lean` / `SolutionTail.lean`, `tail/formalization.yaml`)

Zero custom axioms and zero custom definitions — the four published explicit PNT inequalities used solely on the tail $i \ge 1800$ are supplied directly as pure-Mathlib theorem hypotheses:

1. **Rosser–Schoenfeld (1962, Cor. 1):** $\pi(x) \le 1.25506\, x / \log x$ for all $x \ge 1800$.
2. **Rosser–Schoenfeld (1962, Thm. 9):** $\theta(x) \le 1.01624\, x$ for all $x \ge 1800$.
3. **Rosser–Schoenfeld (1962, Thm. 13):** $\psi(n) - \theta(n) \le 1.42620\,\sqrt{n}$ for all $n \ge 1800$.
4. **Dusart (2010, Prop. 6.8):** for all $x \ge 396{,}738$, there exists a prime $p \in \big(x,\, x(1 + 1/(25\log^2 x))\big]$.

Under these four explicit hypotheses (unused for $i \le 1799$), `SolutionTail.lean` proves:

1. **`Erdos699.erdos_699.variants.of_29_or_ge_35_of_explicit_pnt`** *(Weak `p ≥ i`)*: closes **$i = 29$ and ALL $i \ge 35$** across every $1 \le i < j \le \lfloor n / 2 \rfloor$.
2. **`Erdos699.erdos_szekeres_strengthening.variants.of_ge_44_of_explicit_pnt`** *(Strict `p > i`, zero exceptions)*: closes **ALL $i \ge 44$ plus $\{35, 36, 38, 39, 40, 41, 42\}$** across every $1 \le i < j \le \lfloor n / 2 \rfloor$.

---

## Relation to Prior Work

- **Classical & Prior Formalized Bounds:** The Erdős–Szekeres quadratic bound $j^2 < n$ (`PALOMAR-2026-10-27-000020`, `Erdos699.erdos_699.variants.of_sq_lt`), the 15 partial regimes in `PALOMAR-2026-12-14-000063` ($i \le 2$, boundary $2j \le n \le 2j + 1$, Farey/near-central/sub-power/linear-ratio bands, and $i = 3$ reductions), the uniform prime-divisor criteria and $i \in \{3, 4\}$ row families in `PALOMAR-2026-12-25-000053`, and our companion global sub-quadratic bound $n^{15} < 125^{15} j^{29}$ (`CoderofTheWest/erdos-699-subquadratic`) do not close any index $i \ge 3$ across all $(n, j)$.
- **High-Index Closure Threshold:** The sole prior high-index claim recorded on [`erdosproblems.com/699`](https://www.erdosproblems.com/forum/thread/699/proof-claims) is an unreviewed July 25, 2026 manuscript by Wouter van Doorn and Stefano Rocca claiming $i \ge 1476$ (not formalized in Lean, using orbit polynomials, discriminants, and external prime-gap tables). The present formalization lowers the closed threshold from $1476$ down to **$i = 35$ (plus $i = 29$)** — unconditionally through $i = 1799$ (1,442 newly closed indices below $1476$, plus 324 indices in $[1476, 1799]$) and across the entire infinite tail $i \ge 35$ under four explicit RS62/Dusart inequalities — eliminating orbit polynomials, discriminants, and external prime-gap tables above $420{,}000$.

---

## Proof Architecture

| Module | Lines | Scope | Key Proved Theorems (`Erdos699Track2.*`) |
|---|---:|---|---|
| `Erdos699Track2A.lean` | ~5,470 | 100% Unconditional, PNT-free | Certified fixed-point `atanh` `Real.log` brackets (`SCALE = 10^9`), Robbins (1955) factorial bound (`robbins_log_factorial_le`), superfactorial lower bound (`superfactorial_log_ge`), chunked trial-division primality & prime-chain verifier (`checkPrimeChain_sound`); `L2_1_barycentric_cell` (carry-propagation barycentric cell decomposition), `L2_2_master_triangle_divisibility` (Master Triangle-Binomial Divisibility), `L2_4_no_prime_in_interval`; `L3_1`–`L3_3` (Joint Mod-$p^M$ Three-Way Legendre Cancellation, sharp Level-1 annihilation for $\max(L_a, L_b) < p \le i$, piecewise-linear prime valuation profiles `phiP`), general `L2_5_general_phi_lb`; 25 zero-table coarse-grid blocks closing `[114, 1799]` (`erdos_699_strict_114_to_1799`), 80 slim profiles closing `{29} ∪ [35, 113]`, and 3 stepping-stone prime chains (`erdos_699_of_29_or_35_to_1799`, `erdos_699_strict_of_44_to_1799`). |
| `Erdos699Track2B.lean` | ~500 | Infinite tail `i ≥ 1800` | Pure-Mathlib `L2_5_R_lb_ge_1800` ($R_{\mathrm{lb}}(i) \ge +3.256$) and `L2_5_phi_lb_1800` ($\Phi(n, i) > \frac{i-1}{3}\log(n/i) + 0.024\, i$ for $i \ge 1800, n \ge 40i$); `L2_6_analytic_tail_closure` (strict $p > i$ for all $i \ge 1800$ via 3 regimes: $2i+2 \le n < 40i$ using a 234-prime chain + prime $400{,}009$ + Dusart 2010; $40i \le n < i^2$ using RS62 Thm. 9 & Thm. 13 concavity split; $n \ge i^2$ using RS62 Cor. 1); stitches Track 2A + 2B into `erdos_699_of_29_or_ge_35_of_explicit_pnt` and `erdos_699_strict_of_ge_44_of_explicit_pnt`. |

---

## Repository Files

| File | Purpose |
|---|---|
| `Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml` | **Palomar Entry 1 (Track 2A):** 100% unconditional closure of `i = 29` and `35 ≤ i ≤ 1799` (weak) & `44 ≤ i ≤ 1799` + `{35, 36, 38..42}` (strict). `Solution.lean` imports `Erdos699Track2A` only. |
| `ChallengeTail.lean` / `SolutionTail.lean` / `comparator-tail.json` / `tail/formalization.yaml` | **Palomar Entry 2 (Track 2B):** Full infinite-tail closure `i = 29` and ALL `i ≥ 35` (weak) & ALL `i ≥ 44` + `{35, 36, 38..42}` (strict) under the 4 explicit RS62/Dusart hypotheses. |
| `Erdos699Track2A.lean` | Complete standalone Lean `v4.36.0` `module` proof of Track 2A (zero PNT definitions/hypotheses). |
| `Erdos699Track2B.lean` | Analytic tail (`i ≥ 1800`) and full-tail stitch importing `Erdos699Track2A`. |
| `AxiomAudit.lean` | `#print axioms` audit on all 4 compared declarations and all 24 headline theorems. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Pinned Lean `v4.36.0` + Mathlib `v4.36.0` build environment. |
| `LICENSE` | Apache License 2.0. |

---

## Reproducing the Verification

Requires [elan](https://github.com/leanprover/elan) (which reads `lean-toolchain` = `leanprover/lean4:v4.36.0`):

```bash
lake exe cache get
lake build Erdos699Track2A Erdos699Track2B Solution SolutionTail AxiomAudit
lake build Challenge ChallengeTail
lake env lean AxiomAudit.lean
```

Every audited declaration in `AxiomAudit.lean` reports only standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

---

## Authorship, AI Disclosure, and License

- **Author & Maintainer:** Chris Hunt (`CoderofTheWest`).
- **AI Disclosure:** The proof strategy, Lean 4 formalization, and verification scripts were developed by Chris Hunt with AI assistance (Google Antigravity / Gemini). Every theorem in `Erdos699Track2A.lean`, `Erdos699Track2B.lean`, `Solution.lean`, and `SolutionTail.lean` is checked directly by the Lean `v4.36.0` kernel without `sorry`, `native_decide`, or non-standard axioms. No independent human mathematician has peer-reviewed the proof yet.
- **License:** Apache-2.0 (see [`LICENSE`](LICENSE)).
