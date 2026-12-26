/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Chris Hunt.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adaptation notice: the statements below specialize `Erdos699.erdos_699` and
`Erdos699.erdos_szekeres_strengthening` from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/699.lean` (commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`),
to the full infinite ranges `i = 29 ∨ 35 ≤ i` (weak `p ≥ i`) and
`44 ≤ i ∨ i ∈ {35, 36, 38, 39, 40, 41, 42}` (strict `p > i`), parameterized explicitly by
four classical published explicit Prime Number Theorem inequalities (Rosser–Schoenfeld 1962;
Dusart 2010) stated directly in standard Mathlib primitives with zero custom definitions.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Erdős Problem #699: Full Infinite-Tail Closure (`i = 29` and ALL `i ≥ 35`) under Four Explicit PNT Bounds (Track 2B)

[Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős and Szekeres, 1978; Guy,
*Unsolved Problems in Number Theory*, B31) asks whether for every `1 ≤ i < j ≤ n / 2` there
exists a prime `p ≥ i` dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`, and strengthens
this to `p > i` outside a finite exceptional set. The full conjecture remains open (small
indices `i ∈ {3, …, 28, 30, 31, 32, 33, 34}` are not closed here).

This Challenge module states the **full infinite-tail closures** (Track 2A + Track 2B) with
**zero custom definitions** and **zero custom axioms**: the four classical published explicit
Prime Number Theorem inequalities used solely on the analytic tail `i ≥ 1800` are supplied
explicitly as theorem hypotheses in pure stock Mathlib:

1. **Rosser–Schoenfeld (1962, Cor. 1):** `π(x) ≤ 1.25506 · x / log x` for all `x ≥ 1800`.
2. **Rosser–Schoenfeld (1962, Thm. 9):** `θ(x) ≤ 1.01624 · x` for all `x ≥ 1800`.
3. **Rosser–Schoenfeld (1962, Thm. 13):** `ψ(n) - θ(n) ≤ 1.42620 · √n` for all `n ≥ 1800`.
4. **Dusart (2010, Prop. 6.8):** for all `x ≥ 396,738`, there is a prime
   `p ∈ (x, x · (1 + 1 / (25 · (log x)²))]`.

For `i = 29` and `35 ≤ i ≤ 1799`, the proof does not use these four hypotheses at all (those
cases are proved 100% unconditionally in the companion entry `comparator.json` /
`Challenge.lean`).
-/

@[expose] public section

namespace Erdos699

/--
Erdős Problem #699 holds for `i = 29` and ALL `i ≥ 35`, across every `n` and `j` with
`1 ≤ i < j ≤ n / 2`, assuming the four published explicit Prime Number Theorem inequalities
of Rosser–Schoenfeld (1962, Cor. 1, Thm. 9, Thm. 13) and Dusart (2010, Prop. 6.8) listed as
explicit hypotheses below (zero custom axioms; the range `i = 29` and `35 ≤ i ≤ 1799` is
proved unconditionally without using these hypotheses).
-/
theorem erdos_699.variants.of_29_or_ge_35_of_explicit_pnt :
    (∀ x : ℕ, 1800 ≤ x →
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
        (125506 / 100000 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) →
    (∀ x : ℕ, 1800 ≤ x →
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (101624 / 100000 : ℝ) * (x : ℝ)) →
    (∀ n : ℕ, 1800 ≤ n →
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (142620 / 100000 : ℝ) * Real.sqrt (n : ℝ)) →
    (∀ x : ℕ, 396738 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧
        (p : ℝ) ≤ (x : ℝ) * (1 + 1 / (25 * (Real.log (x : ℝ)) ^ 2))) →
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      (i = 29 ∨ 35 ≤ i) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

/--
The strict Erdős–Szekeres strengthening (`p > i`) holds with zero exceptions for ALL `i ≥ 44`
and every `i ∈ {35, 36, 38, 39, 40, 41, 42}`, across every `n` and `j` with `1 ≤ i < j ≤ n / 2`,
assuming the four published explicit Prime Number Theorem inequalities of Rosser–Schoenfeld
(1962, Cor. 1, Thm. 9, Thm. 13) and Dusart (2010, Prop. 6.8) listed as explicit hypotheses
below (zero custom axioms; `i ≤ 1799` is proved unconditionally without using these hypotheses).
-/
theorem erdos_szekeres_strengthening.variants.of_ge_44_of_explicit_pnt :
    (∀ x : ℕ, 1800 ≤ x →
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
        (125506 / 100000 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) →
    (∀ x : ℕ, 1800 ≤ x →
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (101624 / 100000 : ℝ) * (x : ℝ)) →
    (∀ n : ℕ, 1800 ≤ n →
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (142620 / 100000 : ℝ) * Real.sqrt (n : ℝ)) →
    (∀ x : ℕ, 396738 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧
        (p : ℝ) ≤ (x : ℝ) * (1 + 1 / (25 * (Real.log (x : ℝ)) ^ 2))) →
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      (44 ≤ i ∨ i = 35 ∨ i = 36 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42) →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

end Erdos699
