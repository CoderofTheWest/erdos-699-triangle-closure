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
`(44 ≤ i ∧ i ≤ 1799) ∨ i ∈ {35, 36, 38, 39, 40, 41, 42}` (strict `p > i`).
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Erdos699Track2A

/-!
# Erdős Problem #699: Unconditional Closure for `i = 29` and `35 ≤ i ≤ 1799` (Proved Statements)

The two declarations below have the exact same names and types as in `Challenge.lean` (which
this module does not import). Both proofs come solely from the 100% unconditional, PNT-free
module `Erdos699Track2A.lean`.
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
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  Erdos699Track2.erdos_699_of_29_or_35_to_1799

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
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  Erdos699Track2.erdos_699_strict_of_44_to_1799

end Erdos699
