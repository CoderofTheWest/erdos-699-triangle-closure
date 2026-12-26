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
to the index ranges `i = 29 ∨ (35 ≤ i ∧ i ≤ 1799)` (weak `p ≥ i`) and
`(44 ≤ i ∧ i ≤ 1799) ∨ i ∈ {35, 36, 38, 39, 40, 41, 42}` (strict `p > i`, with zero
exceptional triples).
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Erdős Problem #699: Unconditional Closure for `i = 29` and `35 ≤ i ≤ 1799` (Track 2A)

[Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős and Szekeres, *Some number
theoretic problems on binomial coefficients*, Austral. Math. Soc. Gaz. **5** (1978), 97–99;
Guy, *Unsolved Problems in Number Theory*, B31) asks whether for every `1 ≤ i < j ≤ n / 2`
there exists a prime `p ≥ i` dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`, and
strengthens this to `p > i` outside a finite exceptional set. The full conjecture remains open
and is not claimed here.

This Challenge module states the **100% unconditional, pure stock-Mathlib** finite-index
closures (Track 2A, zero external Prime Number Theorem hypotheses, zero custom definitions):

1. `Erdos699.erdos_699.variants.of_29_or_35_to_1799`: weak `p ≥ i` holds for every
   `1 ≤ i < j ≤ n / 2` with `i = 29` or `35 ≤ i ≤ 1799` (1,766 indices unconditionally closed,
   with no restriction on `j` or `n`).
2. `Erdos699.erdos_szekeres_strengthening.variants.of_44_to_1799`: strict `p > i` holds with
   **zero exceptions** for every `1 ≤ i < j ≤ n / 2` with `44 ≤ i ≤ 1799` or
   `i ∈ {35, 36, 38, 39, 40, 41, 42}` (1,763 indices closed strictly).

A companion Comparator configuration (`comparator-tail.json` / `ChallengeTail.lean`) extends
both theorems unconditionally over `i ≤ 1799` and conditionally on four published explicit PNT
inequalities (Rosser–Schoenfeld 1962; Dusart 2010) to the full infinite tail `i = 29` and
all `i ≥ 35` (weak) / all `i ≥ 44` plus `{35, 36, 38, 39, 40, 41, 42}` (strict).
-/

@[expose] public section

namespace Erdos699

/--
Erdős Problem #699 holds unconditionally for `i = 29` and every `35 ≤ i ≤ 1799`, across all
`n` and `j` with `1 ≤ i < j ≤ n / 2` (weak threshold `p ≥ i`, zero external analytic inputs).
-/
theorem erdos_699.variants.of_29_or_35_to_1799 :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      (i = 29 ∨ (35 ≤ i ∧ i ≤ 1799)) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

/--
The strict Erdős–Szekeres strengthening (`p > i`) holds unconditionally with zero exceptions
for every `44 ≤ i ≤ 1799` and every `i ∈ {35, 36, 38, 39, 40, 41, 42}`, across all `n` and
`j` with `1 ≤ i < j ≤ n / 2` (zero external analytic inputs).
-/
theorem erdos_szekeres_strengthening.variants.of_44_to_1799 :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ((44 ≤ i ∧ i ≤ 1799) ∨ i = 35 ∨ i = 36 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42) →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

end Erdos699
