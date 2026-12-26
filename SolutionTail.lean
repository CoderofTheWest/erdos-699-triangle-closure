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
to the full infinite ranges `i = 29 ∨ 35 ≤ i` and `44 ≤ i ∨ i ∈ {35, 36, 38, 39, 40, 41, 42}`
parameterized explicitly by four published explicit PNT inequalities.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
import Erdos699Track2B

/-!
# Erdős Problem #699: Full Infinite-Tail Closure (`i = 29` and ALL `i ≥ 35`) (Proved Statements)

The two declarations below have the exact same names and types as in `ChallengeTail.lean`
(which this module does not import). Both proofs delegate directly to `Erdos699Track2B.lean`.
-/

@[expose] public section

namespace Erdos699

/--
Erdős Problem #699 holds for `i = 29` and ALL `i ≥ 35`, across every `n` and `j` with
`1 ≤ i < j ≤ n / 2`, assuming the four published explicit Prime Number Theorem inequalities
of Rosser–Schoenfeld (1962, Cor. 1, Thm. 9, Thm. 13) and Dusart (2010, Prop. 6.8).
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
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun h1 h2 h3 h4 => Erdos699Track2.erdos_699_of_29_or_ge_35_of_explicit_pnt ⟨h1, h2, h3, h4⟩

/--
The strict Erdős–Szekeres strengthening (`p > i`) holds with zero exceptions for ALL `i ≥ 44`
and every `i ∈ {35, 36, 38, 39, 40, 41, 42}`, across every `n` and `j` with `1 ≤ i < j ≤ n / 2`,
assuming the four published explicit Prime Number Theorem inequalities of Rosser–Schoenfeld
(1962, Cor. 1, Thm. 9, Thm. 13) and Dusart (2010, Prop. 6.8).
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
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun h1 h2 h3 h4 => Erdos699Track2.erdos_699_strict_of_ge_44_of_explicit_pnt ⟨h1, h2, h3, h4⟩

end Erdos699
