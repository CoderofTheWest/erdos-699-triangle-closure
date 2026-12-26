/-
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
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Erdos699Track2A

@[expose] public section

namespace Erdos699Track2

/-!
# T4: Analytic Tail Closure for All `i ≥ 1800` (`L2.5` + `L2.6`)

- **`L2.5` (100% Pure Stock-Mathlib, ZERO PNT):** Proves `R_lb(i) ≥ +3.256` and
  `Phi(n, i) > ((i - 1) / 3) * log(n / i) + 0.024 * i` for ALL `i ≥ 1800` and `n ≥ 40 * i`.
- **`L2.6` (Three-Regime Closure for ALL `i ≥ 1800`, strict `p > i`):**
  Takes the 4 classical published explicit PNT inequalities (Rosser–Schoenfeld 1962 Cor. 1, Thm. 9,
  Thm. 13; Dusart 2010 Prop. 6.8) as explicit theorem hypotheses (`ExplicitPNTBounds`, zero custom axioms!):
  - **Case 1 (`2i + 2 ≤ n < 40i`):** 3-way split — (1a) `n ≤ 420,000` via 234-prime stepping-stone chain;
    (1b) `n > 420,000, n - i ≤ 396,737` via explicit prime `400,009`; (1c) `n - i ≥ 396,738` via Dusart 2010.
  - **Case 2 (`40i ≤ n < i^2`):** RS62 Thm. 9 & Thm. 13 + critical-point concavity split on `[√40, √i]`.
  - **Case 3 (`i^2 ≤ n`):** RS62 Cor. 1 + direct linear margin from `i = 1800`.
-/

/-- Prime counting function `π(x) = #{p ≤ x : p.Prime}`. -/
def chebyshevPi (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter Nat.Prime).card

/-- First Chebyshev function `θ(x) = ∑_{p ≤ x, prime} log p`. -/
noncomputable def chebyshevTheta (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ)

/-- Second Chebyshev function `ψ(x) = ∑_{p ≤ x, prime} ⌊log_p x⌋ * log p`. -/
noncomputable def chebyshevPsi (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (Nat.log p x : ℝ) * Real.log (p : ℝ)

/-- The four classical published explicit Prime Number Theorem inequalities
(Rosser–Schoenfeld 1962 Cor. 1, Thm. 9, Thm. 13; Dusart 2010 Prop. 6.8),
supplied as explicit hypotheses so the formalization uses ONLY standard Lean axioms. -/
structure ExplicitPNTBounds : Prop where
  /-- Rosser–Schoenfeld (1962, Cor. 1): `π(x) ≤ 1.25506 * x / log x` for `x ≥ 1800`. -/
  rs_pi : ∀ x : ℕ, 1800 ≤ x →
    (chebyshevPi x : ℝ) ≤ (125506 / 100000 : ℝ) * (x : ℝ) / Real.log (x : ℝ)
  /-- Rosser–Schoenfeld (1962, Thm. 9): `θ(x) ≤ 1.01624 * x` for `x ≥ 1800`. -/
  rs_theta : ∀ x : ℕ, 1800 ≤ x →
    chebyshevTheta x ≤ (101624 / 100000 : ℝ) * (x : ℝ)
  /-- Rosser–Schoenfeld (1962, Thm. 13): `ψ(n) - θ(n) ≤ 1.42620 * √n` for `n ≥ 1800`. -/
  rs_psi_sub_theta : ∀ n : ℕ, 1800 ≤ n →
    chebyshevPsi n - chebyshevTheta n ≤ (142620 / 100000 : ℝ) * Real.sqrt (n : ℝ)
  /-- Dusart (2010, Prop. 6.8): prime in `(x, x(1 + 1/(25 log² x))]` for `x ≥ 396,738`. -/
  dusart_prime_gap : ∀ x : ℕ, 396738 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (x : ℝ) * (1 + 1 / (25 * (Real.log (x : ℝ)) ^ 2))

/-! ## Certified Numeric Log Constants (via `T0_LogBounds.lnBounds`) -/

private lemma ln39_chk : (3663561500 : ℤ) ≤ (lnBounds 39).1 := by decide
private lemma ln40_chk : (3688879300 : ℤ) ≤ (lnBounds 40).1 ∧ (lnBounds 40).2 ≤ (3688879600 : ℤ) := by decide
private lemma ln1800_chk : (7495541700 : ℤ) ≤ (lnBounds 1800).1 := by decide
private lemma ln396738_chk : (12891030000 : ℤ) ≤ (lnBounds 396738).1 := by decide

lemma log_39_ge : (3663561500 / 1000000000 : ℝ) ≤ Real.log 39 := by
  have h := log_ge_of_lnBounds (m := 39) (c := 3663561500) (by decide) (by decide) ln39_chk
  norm_num [SCALE] at h; linarith

lemma log_40_bounds :
    (3688879300 / 1000000000 : ℝ) ≤ Real.log 40 ∧ Real.log 40 ≤ (3688879600 / 1000000000 : ℝ) := by
  have h1 := log_ge_of_lnBounds (m := 40) (c := 3688879300) (by decide) (by decide) ln40_chk.1
  have h2 := log_le_of_lnBounds (m := 40) (c := 3688879600) (by decide) (by decide) ln40_chk.2
  norm_num [SCALE] at h1 h2; exact ⟨by linarith, by linarith⟩

lemma log_1800_ge : (7495541700 / 1000000000 : ℝ) ≤ Real.log 1800 := by
  have h := log_ge_of_lnBounds (m := 1800) (c := 7495541700) (by decide) (by decide) ln1800_chk
  norm_num [SCALE] at h; linarith

lemma log_396738_ge : (12891030000 / 1000000000 : ℝ) ≤ Real.log 396738 := by
  have h := log_ge_of_lnBounds (m := 396738) (c := 12891030000) (by decide) (by decide) ln396738_chk
  norm_num [SCALE] at h; linarith

/-! ## Lemma `L2.5` (Pure Stock-Mathlib): `R_lb(i) ≥ +3.256` & `Phi(n, i) > ((i-1)/3) log(n/i) + 0.024 i` -/

/-- **Lemma `L2.5` (Monotone Remainder Bound):** `R_lb(i) ≥ +3.256` for ALL `i ≥ 1800`. -/
theorem L2_5_R_lb_ge_1800 {i : ℕ} (hi : 1800 ≤ i) :
    (3256 / 1000 : ℝ) ≤ R_lb (i : ℝ) := by
  have hmono : R_lb 1800 ≤ R_lb (i : ℝ) := R_lb_mono (by norm_num) (by exact_mod_cast hi)
  have h1800 : (3256 / 1000 : ℝ) ≤ R_lb 1800 := by
    unfold R_lb
    have hlog1800 := log_1800_ge
    have h2 := log_2_bounds
    have h3 := log_3_bounds
    have h23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
    have h2pi := log_two_pi_bounds
    rw [h23]
    linarith
  linarith

/-- **Lemma `L2.5` (Main Pure-Mathlib `Phi` Lower Bound for `i ≥ 1800, n ≥ 40 * i`):** -/
theorem L2_5_phi_lb_1800 {n i j : ℕ}
    (hce : IsCounterexampleAt (i + 1) n i j) (hi : 1800 ≤ i) (hn : 40 * i ≤ n) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    (((i : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (i : ℝ)) + (24 / 1000 : ℝ) * (i : ℝ) <
      (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) := by
  intro L E
  have hgen := L2_5_general_phi_lb hce (by omega : 20 ≤ i)
  have hR := L2_5_R_lb_ge_1800 hi
  have hi_r : (1800 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hn_r : (40 : ℝ) * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpair_ge : Real.log (39 / 40) ≤ Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have hdiv : ((i : ℝ) - 1) / (n : ℝ) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hlog3940 : -(1266 / 100000 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (39 / 40) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [log_39_ge, log_40_bounds.2]
  have hclin_ge : (3738 / 100000 : ℝ) ≤
      (2 / 3 : ℝ) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1)) := by
    have hln4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hln32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
    have hinv : 1 / ((i : ℝ) - 1) ≤ 1 / 1799 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [hln4, hln32]
    linarith [log_2_bounds.1, log_3_bounds.2]
  have hcoeff_ge : (24 / 1000 : ℝ) ≤
      (1 / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) +
        (2 / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1)) := by
    linarith
  have hmul : (24 / 1000 : ℝ) * (i : ℝ) ≤
      (i : ℝ) * ((1 / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) +
        (2 / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1))) := by
    nlinarith
  linarith

/-! ## Case 1 Stepping-Stone Prime Chain (`3593 .. 421103`, step `≤ 1800`) & Bridge Prime `400,009` -/

private def chain1800_0 : List ℕ := [3593, 5393, 7193, 8971, 10771, 12569, 14369, 16141, 17939, 19739, 21529, 23327, 25127, 26927, 28723, 30517, 32309, 34061, 35851, 37649, 39443, 41243, 43037, 44819, 46619, 48413, 50207, 51991, 53791, 55589, 57389, 59183, 60961, 62761, 64553, 66347, 68147, 69941, 71741, 73529, 75329]
private lemma chain1800_0_ok : checkPrimeChain 1800 chain1800_0 = true := by decide
private def chain1800_1 : List ℕ := [75329, 77101, 78901, 80701, 82499, 84299, 86083, 87881, 89681, 91463, 93263, 95063, 96857, 98641, 100417, 102217, 104009, 105769, 107563, 109363, 111149, 112939, 114713, 116507, 118297, 120097, 121889, 123677, 125471, 127271, 129061, 130859, 132647, 134443, 136237, 138007, 139801, 141601, 143401, 145193, 146989]
private lemma chain1800_1_ok : checkPrimeChain 1800 chain1800_1 = true := by decide
private def chain1800_2 : List ℕ := [146989, 148783, 150583, 152381, 154181, 155921, 157721, 159521, 161309, 163109, 164893, 166693, 168491, 170279, 172079, 173867, 175663, 177433, 179233, 181031, 182821, 184609, 186397, 188197, 189997, 191791, 193577, 195359, 197159, 198959, 200731, 202529, 204329, 206123, 207923, 209719, 211507, 213307, 215087, 216877, 218677]
private lemma chain1800_2_ok : checkPrimeChain 1800 chain1800_2 = true := by decide
private def chain1800_3 : List ℕ := [218677, 220471, 222269, 224069, 225859, 227653, 229433, 231223, 233021, 234811, 236609, 238397, 240197, 241993, 243787, 245587, 247381, 249181, 250979, 252779, 254557, 256349, 258143, 259943, 261739, 263537, 265337, 267133, 268927, 270719, 272507, 274301, 276091, 277891, 279689, 281431, 283211, 285007, 286801, 288583, 290383]
private lemma chain1800_3_ok : checkPrimeChain 1800 chain1800_3 = true := by decide
private def chain1800_4 : List ℕ := [290383, 292183, 293983, 295777, 297533, 299333, 301127, 302927, 304723, 306517, 308317, 310117, 311897, 313679, 315467, 317267, 319061, 320861, 322649, 324449, 326219, 328007, 329803, 331603, 333397, 335173, 336961, 338761, 340559, 342359, 344153, 345953, 347747, 349529, 351311, 353099, 354883, 356663, 358459, 360257, 362053]
private lemma chain1800_4_ok : checkPrimeChain 1800 chain1800_4 = true := by decide
private def chain1800_5 : List ℕ := [362053, 363841, 365641, 367427, 369211, 370949, 372739, 374537, 376307, 378101, 379889, 381673, 383459, 385249, 387047, 388837, 390581, 392363, 394157, 395953, 397753, 399541, 401341, 403141, 404941, 406739, 408539, 410339, 412133, 413923, 415721, 417511, 419303, 421103]
private lemma chain1800_5_ok : checkPrimeChain 1800 chain1800_5 = true := by decide

private lemma prime_400009 : Nat.Prime 400009 :=
  prime_of_isPrimeFast (by decide)

private lemma prime_in_window_1800 {n : ℕ} (hlo : 3600 ≤ n) (hhi : n ≤ 420000) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 1800 := by
  if h0 : n ≤ 75329 then
    exact checkPrimeChain_sound 1800 (by decide) chain1800_0 3593 75329 (by decide) rfl rfl chain1800_0_ok n (by omega) (by omega)
  else if h1 : n ≤ 146989 then
    exact checkPrimeChain_sound 1800 (by decide) chain1800_1 75329 146989 (by decide) rfl rfl chain1800_1_ok n (by omega) (by omega)
  else if h2 : n ≤ 218677 then
    exact checkPrimeChain_sound 1800 (by decide) chain1800_2 146989 218677 (by decide) rfl rfl chain1800_2_ok n (by omega) (by omega)
  else if h3 : n ≤ 290383 then
    exact checkPrimeChain_sound 1800 (by decide) chain1800_3 218677 290383 (by decide) rfl rfl chain1800_3_ok n (by omega) (by omega)
  else if h4 : n ≤ 362053 then
    exact checkPrimeChain_sound 1800 (by decide) chain1800_4 290383 362053 (by decide) rfl rfl chain1800_4_ok n (by omega) (by omega)
  else
    exact checkPrimeChain_sound 1800 (by decide) chain1800_5 362053 421103 (by decide) rfl rfl chain1800_5_ok n (by omega) (by omega)

/-! ## Lemma `L2.6`: Three-Regime Closure for ALL `i ≥ 1800` (Strict `p > i`) -/

private lemma rhs_le_chebyshev_case2 {n i j L E : ℕ}
    (hin : i ≤ n) (hn_pos : 0 < n) (hE : 0 < E) :
    (1 / (E : ℝ)) *
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
        (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) ≤
      chebyshevTheta i + (chebyshevPsi n - chebyshevTheta n) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hstep1 :
      (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter] at hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hpsi : (psiP p n i j L L E : ℝ) ≤ (E : ℝ) * (Nat.log p n : ℝ) := by
      exact_mod_cast psiP_le_E_mul_log (i := i) (j := j) (La := L) (Lb := L) (E := E) hp.2 hn_pos
    have hdiv : (1 / (E : ℝ)) * ((psiP p n i j L L E : ℝ) * Real.log (p : ℝ)) ≤
        (1 / (E : ℝ)) * (((E : ℝ) * (Nat.log p n : ℝ)) * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpsi hlogp_nn) (by positivity)
    have heq : (1 / (E : ℝ)) * (((E : ℝ) * (Nat.log p n : ℝ)) * Real.log (p : ℝ)) =
        (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
      field_simp [ne_of_gt hE_pos]
    linarith
  have hstep2 :
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤
        chebyshevTheta i + (chebyshevPsi n - chebyshevTheta n) := by
    unfold chebyshevTheta chebyshevPsi
    rw [← Finset.sum_sub_distrib]
    have hsplit_i :
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, Real.log (p : ℝ)) +
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, ((Nat.log p n : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hsplit_i]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      rw [Finset.mem_filter, Finset.mem_range] at hp
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
      have h1_le : (1 : ℝ) ≤ (Nat.log p n : ℝ) := by
        have h1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using (by omega : p ≤ n))
        exact_mod_cast h1
      nlinarith
  exact le_trans hstep1 hstep2

private lemma rhs_le_chebyshev_case3 {n i j L E : ℕ}
    (hn_pos : 0 < n) (hE : 0 < E) :
    (1 / (E : ℝ)) *
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
        (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) ≤
      (chebyshevPi i : ℝ) * Real.log (n : ℝ) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  rw [Finset.mul_sum]
  calc ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (1 / (E : ℝ)) * ((psiP p n i j L L E : ℝ) * Real.log (p : ℝ))
      ≤ ∑ _p ∈ (Finset.range (i + 1)).filter Nat.Prime, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
        have hpsi : (psiP p n i j L L E : ℝ) ≤ (E : ℝ) * (Nat.log p n : ℝ) := by
          exact_mod_cast psiP_le_E_mul_log (i := i) (j := j) (La := L) (Lb := L) (E := E) hp.2 hn_pos
        have hstep : (1 / (E : ℝ)) * ((psiP p n i j L L E : ℝ) * Real.log (p : ℝ)) ≤
            (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpsi hlogp_nn) (show (0 : ℝ) ≤ 1 / (E : ℝ) by positivity)
          have heq : (1 / (E : ℝ)) * (((E : ℝ) * (Nat.log p n : ℝ)) * Real.log (p : ℝ)) =
              (Nat.log p n : ℝ) * Real.log (p : ℝ) := by field_simp [ne_of_gt hE_pos]
          linarith
        have hpow_le : ((p ^ Nat.log p n : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self p hn_pos.ne'
        have hlog_pow : (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
          have hpos_pow : (0 : ℝ) < ((p ^ Nat.log p n : ℕ) : ℝ) := by
            exact_mod_cast pow_pos hp.2.pos _
          have h := Real.log_le_log hpos_pow hpow_le
          rwa [Nat.cast_pow, Real.log_pow] at h
        exact le_trans hstep hlog_pow
    _ = (chebyshevPi i : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- First-derivative concavity minimization lemma: if `g(t) = A * log t - B * t - C` with `A > 0, B > 0`
satisfies `0 ≤ g a` and `0 ≤ g b` (`0 < a ≤ b`), then `0 ≤ g t` for ALL `t ∈ [a, b]`. -/
private lemma concave_log_linear_nonneg {A B C a b t : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hga : 0 ≤ A * Real.log a - B * a - C) (hgb : 0 ≤ A * Real.log b - B * b - C) :
    0 ≤ A * Real.log t - B * t - C := by
  set g : ℝ → ℝ := fun s => A * Real.log s - B * s - C
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt g (A / s - B) s := by
    intro s hs
    have h1 : HasDerivAt (fun y : ℝ => A * Real.log y - B * y - C) (A * s⁻¹ - B * 1 - 0) s :=
      (((Real.hasDerivAt_log (ne_of_gt hs)).const_mul A).sub
        ((hasDerivAt_id s).const_mul B)).sub (hasDerivAt_const s C)
    have hd : A / s - B = A * s⁻¹ - B * 1 - 0 := by ring
    rwa [← hd] at h1
  set t0 := A / B
  by_cases ht0 : t ≤ t0
  · have hmono : MonotoneOn g (Set.Icc a t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a t)
      · exact fun s hs => (hderiv s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv s (lt_of_lt_of_le ha (interior_subset hs).1)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha hs'.1
        rw [(hderiv s hs_pos).deriv]
        have hs_le : s ≤ A / B := le_trans hs'.2 ht0
        have : B * s ≤ A := by rwa [le_div_iff₀ hB, mul_comm] at hs_le
        have : B ≤ A / s := (le_div_iff₀ hs_pos).mpr this
        linarith
    exact le_trans hga (hmono ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat)
  · push Not at ht0
    have hanti : AntitoneOn g (Set.Icc t b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t b)
      · exact fun s hs => (hderiv s (lt_of_lt_of_le ha (le_trans hat hs.1))).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv s (lt_of_lt_of_le ha (le_trans hat (interior_subset hs).1))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha (le_trans hat hs'.1)
        rw [(hderiv s hs_pos).deriv]
        have hs_ge : A / B ≤ s := le_trans ht0.le hs'.1
        have : A ≤ B * s := by rwa [div_le_iff₀ hB, mul_comm] at hs_ge
        have : A / s ≤ B := (div_le_iff₀ hs_pos).mpr this
        linarith
    exact le_trans hgb (hanti ⟨le_rfl, htb⟩ ⟨htb, le_rfl⟩ htb)

/-- **Lemma `L2.6` (Full Analytic Tail Closure for ALL `i ≥ 1800`, Strict `p > i`):**
Conditional ONLY on the 4 explicit published PNT inequalities `ExplicitPNTBounds`. -/
theorem L2_6_analytic_tail_closure (hPNT : ExplicitPNTBounds) :
    ∀ n i j : ℕ, 1800 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi hij hjn
  by_contra hno
  push Not at hno
  have hce : IsCounterexampleAt (i + 1) n i j := ⟨by omega, hij, hjn, fun p hp hge => hno p hp (by omega)⟩
  have hL24 := L2_4_no_prime_in_interval hce le_rfl
  by_cases hcase1 : n < 40 * i
  · by_cases h1a : n ≤ 420000
    · obtain ⟨p, hp, hpn, hgap⟩ := prime_in_window_1800 (by omega : 3600 ≤ n) h1a
      exact hL24 p hp (by omega) hpn
    · by_cases h1b : n - i ≤ 396737
      · exact hL24 400009 prime_400009 (by omega) (by omega)
      · set x := n - i
        have hx : 396738 ≤ x := by omega
        obtain ⟨p, hp, hxp, hp_le⟩ := hPNT.dusart_prime_gap x hx
        have hlogx : (1289 / 100 : ℝ) ≤ Real.log (x : ℝ) := by
          have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hx : (396738 : ℝ) ≤ (x : ℝ))
          linarith [log_396738_ge]
        have hden : (4153 : ℝ) ≤ 25 * (Real.log (x : ℝ)) ^ 2 := by nlinarith
        have hinv : 1 / (25 * (Real.log (x : ℝ)) ^ 2) ≤ 1 / 4153 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        have hx_lt : (x : ℝ) < 39 * (i : ℝ) := by exact_mod_cast (by omega : x < 39 * i)
        have hp_lt_n : (p : ℝ) < (n : ℝ) := by
          have hxn : (x : ℝ) + (i : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : x + i = n)
          have hterm : (x : ℝ) * (1 / (25 * (Real.log (x : ℝ)) ^ 2)) ≤ (x : ℝ) / 4153 := by
            have := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg x)
            linarith
          have hi_r : (1800 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          nlinarith
        have hp_le_n : p ≤ n := by
          have : (p : ℝ) ≤ (n : ℝ) := le_of_lt hp_lt_n
          exact_mod_cast this
        exact hL24 p hp hxp hp_le_n
  · push Not at hcase1
    have hphi := L2_5_phi_lb_1800 hce hi hcase1
    set L := 2 * i / 3
    set E := 3 * L - (i - 1)
    have hE_pos : 0 < E := (residue_bounds_mod3 (by omega : 4 ≤ i)).1
    have hi_r : (1800 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
    have hlogi : (749554 / 100000 : ℝ) ≤ Real.log (i : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) hi_r
      linarith [log_1800_ge]
    by_cases hcase2 : n < i ^ 2
    · have hU1 := rhs_le_chebyshev_case2 (n := n) (i := i) (j := j) (L := L) (E := E) (by omega) (by omega) hE_pos
      have htheta := hPNT.rs_theta i hi
      have hpsi := hPNT.rs_psi_sub_theta n (by omega)
      have hlt_comb : (((i : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (i : ℝ)) + (24 / 1000 : ℝ) * (i : ℝ) <
          (101624 / 100000 : ℝ) * (i : ℝ) + (142620 / 100000 : ℝ) * Real.sqrt (n : ℝ) := by
        linarith
      set t := Real.sqrt ((n : ℝ) / (i : ℝ))
      have ht_sq : t ^ 2 = (n : ℝ) / (i : ℝ) := Real.sq_sqrt (by positivity)
      have hlog_ni : Real.log ((n : ℝ) / (i : ℝ)) = 2 * Real.log t := by
        rw [← ht_sq, Real.log_pow]; push_cast; ring
      have hsqrt_n : Real.sqrt (n : ℝ) = Real.sqrt (i : ℝ) * t := by
        have h1 : (n : ℝ) = (i : ℝ) * ((n : ℝ) / (i : ℝ)) := by field_simp [ne_of_gt hi_pos]
        conv_lhs => rw [h1]
        exact Real.sqrt_mul hi_pos.le _
      have ha_le_t : Real.sqrt 40 ≤ t := by
        apply Real.sqrt_le_sqrt
        rw [le_div_iff₀ hi_pos]
        exact_mod_cast hcase1
      have ht_le_b : t ≤ Real.sqrt (i : ℝ) := by
        apply Real.sqrt_le_sqrt
        rw [div_le_iff₀ hi_pos]
        have : (n : ℝ) ≤ (i : ℝ) * (i : ℝ) := by
          have : n ≤ i * i := by nlinarith
          exact_mod_cast this
        exact this
      have hga : 0 ≤ (2 * ((i : ℝ) - 1) / 3) * Real.log (Real.sqrt 40) -
          (142620 / 100000 * Real.sqrt (i : ℝ)) * Real.sqrt 40 - (99224 / 100000 : ℝ) * (i : ℝ) := by
        have hlog_s40 : 2 * Real.log (Real.sqrt 40) = Real.log 40 := by
          rw [Real.log_sqrt (by norm_num)]; ring
        have hsqrt_bound : Real.sqrt (i : ℝ) * Real.sqrt 40 ≤ (i : ℝ) * (10 / 67 : ℝ) := by
          have hsq : (Real.sqrt (i : ℝ) * Real.sqrt 40) ^ 2 ≤ ((i : ℝ) * (10 / 67 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hi_pos.le, Real.sq_sqrt (by norm_num)]
            nlinarith
          have hpos_r : 0 ≤ (i : ℝ) * (10 / 67 : ℝ) := by positivity
          have hpos_l : 0 ≤ Real.sqrt (i : ℝ) * Real.sqrt 40 := by positivity
          nlinarith
        have h40 := log_40_bounds.1
        nlinarith [hlog_s40, hsqrt_bound, h40]
      have hgb : 0 ≤ (2 * ((i : ℝ) - 1) / 3) * Real.log (Real.sqrt (i : ℝ)) -
          (142620 / 100000 * Real.sqrt (i : ℝ)) * Real.sqrt (i : ℝ) - (99224 / 100000 : ℝ) * (i : ℝ) := by
        have hlog_si : 2 * Real.log (Real.sqrt (i : ℝ)) = Real.log (i : ℝ) := by
          rw [Real.log_sqrt hi_pos.le]; ring
        have hsq_si : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) = (i : ℝ) := Real.mul_self_sqrt hi_pos.le
        have h1 : (2 * ((i : ℝ) - 1) / 3) * Real.log (Real.sqrt (i : ℝ)) = (((i : ℝ) - 1) / 3) * Real.log (i : ℝ) := by
          rw [← hlog_si]; ring
        nlinarith [h1, hsq_si, hlogi]
      have hconc := concave_log_linear_nonneg
        (A := 2 * ((i : ℝ) - 1) / 3) (B := 142620 / 100000 * Real.sqrt (i : ℝ))
        (C := (99224 / 100000 : ℝ) * (i : ℝ))
        (a := Real.sqrt 40) (b := Real.sqrt (i : ℝ)) (t := t)
        (by linarith) (by positivity) (Real.sqrt_pos.mpr (by norm_num))
        ha_le_t ht_le_b hga hgb
      rw [hlog_ni, hsqrt_n] at hlt_comb
      linarith
    · push Not at hcase2
      have hU3 := rhs_le_chebyshev_case3 (n := n) (i := i) (j := j) (L := L) (E := E) (by omega) hE_pos
      have hpi := hPNT.rs_pi i hi
      have hlogn_ge : 2 * Real.log (i : ℝ) ≤ Real.log (n : ℝ) := by
        have h1 : Real.log ((i : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hcase2)
        rw [Real.log_pow] at h1; push_cast at h1; exact h1
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hlt_comb : (((i : ℝ) - 1) / 3) * (Real.log (n : ℝ) - Real.log (i : ℝ)) + (24 / 1000 : ℝ) * (i : ℝ) <
          ((125506 / 100000 : ℝ) * (i : ℝ) / Real.log (i : ℝ)) * Real.log (n : ℝ) := by
        have hdiv : Real.log ((n : ℝ) / (i : ℝ)) = Real.log (n : ℝ) - Real.log (i : ℝ) :=
          Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (ne_of_gt hi_pos)
        rw [hdiv] at hphi
        have hmul := mul_le_mul_of_nonneg_right hpi hlogn_nn
        linarith
      have hlogi_pos : 0 < Real.log (i : ℝ) := by linarith
      have hslope : (125506 / 100000 : ℝ) * (i : ℝ) / Real.log (i : ℝ) ≤ ((i : ℝ) - 1) / 3 := by
        rw [div_le_iff₀ hlogi_pos]
        nlinarith [hlogi]
      have hstep : (((i : ℝ) - 1) / 3 - (125506 / 100000 : ℝ) * (i : ℝ) / Real.log (i : ℝ)) *
          (Real.log (n : ℝ) - 2 * Real.log (i : ℝ)) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      have hval_i2 : 0 ≤ (((i : ℝ) - 1) / 3) * Real.log (i : ℝ) + (24 / 1000 : ℝ) * (i : ℝ) -
          ((125506 / 100000 : ℝ) * (i : ℝ) / Real.log (i : ℝ)) * (2 * Real.log (i : ℝ)) := by
        have hcancel : ((125506 / 100000 : ℝ) * (i : ℝ) / Real.log (i : ℝ)) * (2 * Real.log (i : ℝ)) =
            (251012 / 100000 : ℝ) * (i : ℝ) := by
          field_simp [ne_of_gt hlogi_pos]; ring
        rw [hcancel]
        nlinarith [hlogi]
      linarith

/-!
# Main Entrypoint: Erdős Problem #699 — Stage 2 Track 2

Stitches Track 2A (`T0_LogBounds`, `T1_BarycentricTriangle`, `T2_ThreeWayLegendre`,
`T3_FiniteRangeClosure` — 100% unconditional, pure stock-Mathlib, ZERO PNT assumptions)
with Track 2B (`T4_AnalyticTail` — parametric on the 4 published explicit PNT inequalities
in `ExplicitPNTBounds`, ZERO custom axioms).

Headline exports (exact `FormalConjectures/ErdosProblems/699.lean` signatures):
1. `erdos_699_of_29_or_35_to_1799` (100% unconditional, pure Mathlib — weak `p ≥ i` for `i = 29` and `35 ≤ i ≤ 1799`)
2. `erdos_699_strict_of_44_to_1799` (100% unconditional, pure Mathlib — strict `p > i` for `44 ≤ i ≤ 1799` and `{35, 36, 38, 39, 40, 41, 42}`)
3. `erdos_699_of_29_or_ge_35_of_explicit_pnt` (full infinite closure of `i = 29` and ALL `i ≥ 35`, conditional only on `ExplicitPNTBounds`)
4. `erdos_699_strict_of_ge_44_of_explicit_pnt` (full infinite strict closure of ALL `i ≥ 44` plus `{35, 36, 38, 39, 40, 41, 42}`, conditional only on `ExplicitPNTBounds`)
-/

/-- **Track 2B Headline Theorem (Full Infinite Weak `erdos_699` for `i = 29` and ALL `i ≥ 35`):**
Conditional ONLY on the 4 classical explicit published PNT inequalities `ExplicitPNTBounds`
(Rosser–Schoenfeld 1962 Cor. 1, Thm. 9, Thm. 13; Dusart 2010 Prop. 6.8). -/
theorem erdos_699_of_29_or_ge_35_of_explicit_pnt (hPNT : ExplicitPNTBounds) :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → (i = 29 ∨ 35 ≤ i) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi1 hij hjn hrange
  by_cases h1799 : i ≤ 1799
  · exact erdos_699_of_29_or_35_to_1799 n i j hi1 hij hjn (by omega)
  · obtain ⟨p, hp, hlt, hdvd⟩ := L2_6_analytic_tail_closure hPNT n i j (by omega) hij hjn
    exact ⟨p, hp, by omega, hdvd⟩

/-- **Track 2B Headline Theorem (Full Infinite Strict `erdos_szekeres_strengthening` for ALL `i ≥ 44` + `{35, 36, 38..42}`):**
Conditional ONLY on the 4 classical explicit published PNT inequalities `ExplicitPNTBounds`
(Rosser–Schoenfeld 1962 Cor. 1, Thm. 9, Thm. 13; Dusart 2010 Prop. 6.8). -/
theorem erdos_699_strict_of_ge_44_of_explicit_pnt (hPNT : ExplicitPNTBounds) :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
      (44 ≤ i ∨ i = 35 ∨ i = 36 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42) →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi1 hij hjn hrange
  by_cases h1799 : i ≤ 1799
  · exact erdos_699_strict_of_44_to_1799 n i j hi1 hij hjn (by omega)
  · exact L2_6_analytic_tail_closure hPNT n i j (by omega) hij hjn

end Erdos699Track2
