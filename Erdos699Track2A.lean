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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem #699 — Stage 2 Track 2A (100% Unconditional, Pure Stock-Mathlib)

Standalone, ZERO-`sorry`, ZERO-`native_decide`, ZERO-`set_option`, ZERO-PNT-assumption Lean v4.36.0 proof of:
- Weak `erdos_699` (`p ≥ i`) for `i = 29` and ALL `35 ≤ i ≤ 1799`
- Strict `erdos_szekeres_strengthening` (`p > i`) for ALL `44 ≤ i ≤ 1799` plus `{35, 36, 38, 39, 40, 41, 42}`
-/

@[expose] public section

namespace Erdos699Track2

/-! ## Section: T0_LogBounds.lean -/

/-!
# T0: Pure Stock-Mathlib Real Logarithm Brackets, Robbins/Superfactorial Bounds & Prime-Chain Verifier

Pure-kernel stock-Mathlib formalization (standard Lean axioms only).
Provides:
1. Certified pure-integer `atanh` fixed-point bounds (`SCALE = 10^9`) for `Real.log m`.
2. Robbins' (1955) upper bound `log (n!) ≤ n log n - n + (1/2) log (2πn) + 1/(12n)`.
3. Elementary inductive lower bound on `∑ m ∈ Icc 1 L, log (m!)` (superfactorial).
4. Pure-kernel prime-chain verifier (using a verified complete list of primes `≤ 653`).
-/

/-! ## Part 1: Certified Fixed-Point `atanh` Logarithm Engine (`SCALE = 10^9`) -/

def SCALE : ℕ := 1000000000

lemma scale_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]

/-- Finite odd-power polynomial `2 * ∑_{k=0}^{K-1} x^(2k+1) / (2k+1)`. -/
noncomputable def atanhPoly (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, 2 * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

lemma atanhPoly_zero (K : ℕ) : atanhPoly K 0 = 0 := by
  simp [atanhPoly]

lemma hasDerivAt_atanhPoly (K : ℕ) (x : ℝ) :
    HasDerivAt (atanhPoly K) (∑ k ∈ Finset.range K, 2 * x ^ (2 * k)) x := by
  unfold atanhPoly
  have hterm : ∀ k ∈ Finset.range K,
      HasDerivAt (fun t : ℝ => 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (2 * x ^ (2 * k)) x := by
    intro k _
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x := by
      simpa using hasDerivAt_pow (2 * k + 1) x
    have hmul := (hpow.const_mul (2 : ℝ)).div_const (2 * (k : ℝ) + 1)
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    convert hmul using 1
    push_cast
    field_simp [hne]
  simpa using HasDerivAt.fun_sum hterm

lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have h_eq : (fun t : ℝ => Real.log ((1 + t) / (1 - t))) =ᶠ[nhds x]
      (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t)) := by
    have hopen : IsOpen ({t : ℝ | 0 < 1 + t} ∩ {t : ℝ | 0 < 1 - t}) :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_id))
    filter_upwards [hopen.mem_nhds ⟨hp, hm⟩] with t ht
    exact Real.log_div (ne_of_gt ht.1) (ne_of_gt ht.2)
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log (ne_of_gt hp)
    simpa using this
  have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x := by
    have := ((hasDerivAt_id x).const_sub 1).log (ne_of_gt hm)
    simpa using this
  have hd := hd1.sub hd2
  refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
  have h1x : 1 + x ≠ 0 := ne_of_gt hp
  have h2x : 1 - x ≠ 0 := ne_of_gt hm
  have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [h1x, h2x, hsq]
  ring

lemma atanhPoly_le_log_and_log_le (K : ℕ) {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    atanhPoly K x ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      atanhPoly K x + 2 * x ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - c ^ 2)) := by
  have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hgeom : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) c →
      2 / (1 - t ^ 2) - ∑ k ∈ Finset.range K, 2 * t ^ (2 * k) =
      2 * t ^ (2 * K) / (1 - t ^ 2) := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hc1
    have ht2 : t ^ 2 ≠ 1 := by nlinarith [ht.1]
    have hsum : ∑ k ∈ Finset.range K, (2 : ℝ) * t ^ (2 * k) =
        2 * ((1 - (t ^ 2) ^ K) / (1 - t ^ 2)) := by
      rw [← Finset.mul_sum]
      congr 1
      have hpow : ∀ k, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hpow]
      rw [geom_sum_eq ht2]
      have hne : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht2
      have hne' : 1 - t ^ 2 ≠ 0 := fun h => ht2 (by linarith)
      field_simp [hne, hne']
      ring
    rw [hsum, ← pow_mul]
    have hne : 1 - t ^ 2 ≠ 0 := fun h => ht2 (by linarith)
    field_simp [hne]
    ring
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) c,
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)) - atanhPoly K s)
        (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 := hasDerivAt_log_one_add_div_one_sub (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hc1)
    have h2 := hasDerivAt_atanhPoly K t
    exact (h1.sub h2).congr_deriv (hgeom t ht)
  constructor
  · -- Lower bound: f(t) = log((1+t)/(1-t)) - atanhPoly K t is monotone on [0, c]
    set f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - atanhPoly K s
    have hmono : MonotoneOn f (Set.Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hf_deriv t ht').deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hc1]
        have hnum : 0 ≤ 2 * t ^ (2 * K) := by
          have : 0 ≤ t ^ (2 * K) := pow_nonneg ht'.1 _
          linarith
        exact div_nonneg hnum hden.le
    have h0le := hmono ⟨le_rfl, hc0⟩ ⟨hx0, hxc⟩ hx0
    have hf0 : f 0 = 0 := by simp [f, atanhPoly_zero]
    linarith
  · -- Upper bound: g(t) = tail(t) - f(t) is monotone on [0, c]
    set g : ℝ → ℝ := fun s =>
      2 * s ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - c ^ 2)) -
      (Real.log ((1 + s) / (1 - s)) - atanhPoly K s)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) c,
        HasDerivAt g (2 * t ^ (2 * K) / (1 - c ^ 2) - 2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
      intro t ht
      have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * K + 1)) ((2 * K + 1 : ℕ) * t ^ (2 * K)) t := by
        simpa using hasDerivAt_pow (2 * K + 1) t
      have htail : HasDerivAt
          (fun s : ℝ => 2 * s ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - c ^ 2)))
          (2 * t ^ (2 * K) / (1 - c ^ 2)) t := by
        have hm := (hpow.const_mul (2 : ℝ)).div_const ((2 * (K : ℝ) + 1) * (1 - c ^ 2))
        convert hm using 1
        have hne1 : (2 * (K : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have hne2 : 1 - c ^ 2 ≠ 0 := ne_of_gt hc2_pos
        push_cast
        field_simp [hne1, hne2]
      exact htail.sub (hf_deriv t ht)
    have hmono : MonotoneOn g (Set.Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hc1]
        have hle : 1 - c ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hnum : 0 ≤ 2 * t ^ (2 * K) := by
          have := pow_nonneg ht'.1 (2 * K); linarith
        have := div_le_div_of_nonneg_left hnum hc2_pos hle
        linarith
    have h0le := hmono ⟨le_rfl, hc0⟩ ⟨hx0, hxc⟩ hx0
    have hg0 : g 0 = 0 := by simp [g, atanhPoly_zero]
    linarith

/-- Integer sum computing lower/upper brackets for `SCALE * atanhPoly K (a / b)`. -/
def atanhPosLoop (a2 b2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, lo, hi => (lo, hi)
  | t + 1, k, ap, bp, lo, hi =>
      let q := (2 * SCALE * ap) / (k * bp)
      atanhPosLoop a2 b2 t (k + 2) (ap * a2) (bp * b2) (lo + q) (hi + q + 1)

lemma atanhPosLoop_spec (a b : ℕ) (hb : 0 < b) :
    ∀ (t k0 : ℕ) (lo0 hi0 : ℕ),
      let res := atanhPosLoop (a * a) (b * b) t (2 * k0 + 1) (a ^ (2 * k0 + 1)) (b ^ (2 * k0 + 1)) lo0 hi0
      ((res.1 : ℝ) - (lo0 : ℝ)) ≤
        (SCALE : ℝ) * (∑ j ∈ Finset.range t, 2 * ((a : ℝ) / b) ^ (2 * (k0 + j) + 1) / (2 * ((k0 + j : ℕ) : ℝ) + 1)) ∧
      (SCALE : ℝ) * (∑ j ∈ Finset.range t, 2 * ((a : ℝ) / b) ^ (2 * (k0 + j) + 1) / (2 * ((k0 + j : ℕ) : ℝ) + 1)) ≤
        ((res.2 : ℝ) - (hi0 : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro k0 lo0 hi0
    simp [atanhPosLoop]
  | succ t ih =>
    intro k0 lo0 hi0
    dsimp only [atanhPosLoop]
    set k := 2 * k0 + 1
    set ap := a ^ k
    set bp := b ^ k
    set q := (2 * SCALE * ap) / (k * bp)
    have hpow_a : ap * (a * a) = a ^ (2 * (k0 + 1) + 1) := by
      simp only [ap, k]; ring
    have hpow_b : bp * (b * b) = b ^ (2 * (k0 + 1) + 1) := by
      simp only [bp, k]; ring
    have hk2 : k + 2 = 2 * (k0 + 1) + 1 := by omega
    have hrec := ih (k0 + 1) (lo0 + q) (hi0 + q + 1)
    have hden_pos : 0 < k * bp := Nat.mul_pos (by omega) (pow_pos hb _)
    have hq_le : (q : ℝ) ≤ (2 * (SCALE : ℝ) * (ap : ℝ)) / ((k : ℝ) * (bp : ℝ)) := by
      rw [le_div_iff₀ (by exact_mod_cast hden_pos)]
      exact_mod_cast Nat.div_mul_le_self (2 * SCALE * ap) (k * bp)
    have hq_ge : (2 * (SCALE : ℝ) * (ap : ℝ)) / ((k : ℝ) * (bp : ℝ)) ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hden_pos)]
      have hlt : 2 * SCALE * ap < q * (k * bp) + k * bp := Nat.lt_div_mul_add hden_pos
      have hle : 2 * SCALE * ap ≤ (q + 1) * (k * bp) := by
        have : q * (k * bp) + k * bp = (q + 1) * (k * bp) := by ring
        omega
      exact_mod_cast hle
    have hterm_eq : (2 * (SCALE : ℝ) * (ap : ℝ)) / ((k : ℝ) * (bp : ℝ)) =
        (SCALE : ℝ) * (2 * ((a : ℝ) / b) ^ (2 * k0 + 1) / (2 * (k0 : ℝ) + 1)) := by
      have hbp_ne : (b : ℝ) ^ (2 * k0 + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
      have hk_ne : (2 * (k0 : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k0]
      simp only [ap, bp, k]
      push_cast
      rw [div_pow]
      field_simp [hbp_ne, hk_ne]
    have hsum_split :
        ∑ j ∈ Finset.range (t + 1), 2 * ((a : ℝ) / b) ^ (2 * (k0 + j) + 1) / (2 * ((k0 + j : ℕ) : ℝ) + 1) =
        2 * ((a : ℝ) / b) ^ (2 * k0 + 1) / (2 * (k0 : ℝ) + 1) +
        ∑ j ∈ Finset.range t, 2 * ((a : ℝ) / b) ^ (2 * ((k0 + 1) + j) + 1) / (2 * (((k0 + 1) + j : ℕ) : ℝ) + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show k0 + (j + 1) = k0 + 1 + j by omega]
    rw [hk2, hpow_a, hpow_b]
    rw [hsum_split, mul_add (SCALE : ℝ)]
    have hlo_cast : ((lo0 + q : ℕ) : ℝ) = (lo0 : ℝ) + (q : ℝ) := by push_cast; ring
    have hhi_cast : ((hi0 + q + 1 : ℕ) : ℝ) = (hi0 : ℝ) + (q : ℝ) + 1 := by push_cast; ring
    dsimp only at hrec ⊢
    rw [hlo_cast, hhi_cast] at hrec
    constructor <;> linarith

/-- Verified literal bounds for `SCALE * Real.log 2` via 12 terms of `2 * atanh(1/3)`. -/
def ln2LoopRes : ℕ × ℕ := atanhPosLoop 1 9 12 1 1 3 0 0
def LN2_LO_NAT : ℕ := 693147165
def LN2_HI_NAT : ℕ := 693147195
def LN2_LO : ℤ := (LN2_LO_NAT : ℤ)
def LN2_HI : ℤ := (LN2_HI_NAT : ℤ)

private lemma ln2LoopRes_check : LN2_LO_NAT ≤ ln2LoopRes.1 ∧ ln2LoopRes.2 + 1 ≤ LN2_HI_NAT := by
  decide

lemma ln2_bounds :
    (LN2_LO : ℝ) / (SCALE : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (LN2_HI : ℝ) / (SCALE : ℝ) := by
  have hspec := atanhPosLoop_spec 1 3 (by decide) 12 0 0 0
  have hpoly : atanhPoly 12 ((1 : ℝ) / 3) =
      ∑ j ∈ Finset.range 12, 2 * ((1 : ℝ) / 3) ^ (2 * (0 + j) + 1) / (2 * ((0 + j : ℕ) : ℝ) + 1) := by
    simp [atanhPoly]
  have hat := atanhPoly_le_log_and_log_le 12 (c := (1 : ℝ) / 3) (x := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  have h2eq : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [h2eq] at hat
  have htail : (SCALE : ℝ) * (2 * ((1 : ℝ) / 3) ^ (2 * 12 + 1) / ((2 * (12 : ℝ) + 1) * (1 - ((1 : ℝ) / 3) ^ 2))) ≤ 1 := by
    norm_num [SCALE]
  have hchk := ln2LoopRes_check
  have hlo_le : (LN2_LO : ℝ) ≤ (ln2LoopRes.1 : ℝ) := by
    change ((LN2_LO_NAT : ℤ) : ℝ) ≤ (ln2LoopRes.1 : ℝ)
    exact_mod_cast hchk.1
  have hhi_le : (ln2LoopRes.2 : ℝ) + 1 ≤ (LN2_HI : ℝ) := by
    change (ln2LoopRes.2 : ℝ) + 1 ≤ ((LN2_HI_NAT : ℤ) : ℝ)
    exact_mod_cast hchk.2
  have hs := scale_pos
  have hspec' : (ln2LoopRes.1 : ℝ) ≤ (SCALE : ℝ) * atanhPoly 12 ((1 : ℝ) / 3) ∧
      (SCALE : ℝ) * atanhPoly 12 ((1 : ℝ) / 3) ≤ (ln2LoopRes.2 : ℝ) := by
    dsimp only at hspec
    rw [hpoly]
    simpa [ln2LoopRes] using hspec
  constructor
  · rw [div_le_iff₀ hs]
    nlinarith [hat.1, hspec'.1, hlo_le]
  · rw [le_div_iff₀ hs]
    nlinarith [hat.2, hspec'.2, hhi_le, htail]

/-- Fixed-point `SCALE * log(p / q)` for `2/3 ≤ p/q ≤ 4/3` using 7 terms of `atanh`. -/
def atanhRatioBounds (p q : ℕ) : ℤ × ℤ :=
  if p == q then (0, 0)
  else if q < p then
    let a := p - q
    let b := p + q
    let r := atanhPosLoop (a * a) (b * b) 7 1 a b 0 0
    ((r.1 : ℤ), ((r.2 + 1 : ℕ) : ℤ))
  else
    let a := q - p
    let b := p + q
    let r := atanhPosLoop (a * a) (b * b) 7 1 a b 0 0
    (-((r.2 + 1 : ℕ) : ℤ), -(r.1 : ℤ))

lemma atanhRatioBounds_spec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hlo : 2 * q ≤ 3 * p) (hhi : 3 * p ≤ 4 * q) :
    ((atanhRatioBounds p q).1 : ℝ) / (SCALE : ℝ) ≤ Real.log ((p : ℝ) / q) ∧
    Real.log ((p : ℝ) / q) ≤ ((atanhRatioBounds p q).2 : ℝ) / (SCALE : ℝ) := by
  have hs := scale_pos
  have htail_bound : ∀ {a b : ℕ}, 0 < b → 5 * a ≤ b →
      (SCALE : ℝ) * (2 * ((a : ℝ) / b) ^ (2 * 7 + 1) / ((2 * (7 : ℝ) + 1) * (1 - ((1 : ℝ) / 5) ^ 2))) ≤ 1 := by
    intro a b hb h5
    have hratio : (a : ℝ) / b ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
      exact_mod_cast (by linarith : a * 5 ≤ 1 * b)
    have hpow : ((a : ℝ) / b) ^ 15 ≤ ((1 : ℝ) / 5) ^ 15 :=
      pow_le_pow_left₀ (by positivity) hratio 15
    have hnum : (SCALE : ℝ) * (2 * ((1 : ℝ) / 5) ^ 15 / ((2 * (7 : ℝ) + 1) * (1 - ((1 : ℝ) / 5) ^ 2))) ≤ 1 := by
      norm_num [SCALE]
    have hden : 0 < (2 * (7 : ℝ) + 1) * (1 - ((1 : ℝ) / 5) ^ 2) := by norm_num
    have hstep : (SCALE : ℝ) * (2 * ((a : ℝ) / b) ^ 15 / ((2 * (7 : ℝ) + 1) * (1 - ((1 : ℝ) / 5) ^ 2))) ≤
        (SCALE : ℝ) * (2 * ((1 : ℝ) / 5) ^ 15 / ((2 * (7 : ℝ) + 1) * (1 - ((1 : ℝ) / 5) ^ 2))) := by
      gcongr
    exact le_trans hstep hnum
  unfold atanhRatioBounds
  by_cases heq : p = q
  · subst heq
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [div_self hp_ne]
  · have hbeq : (p == q) = false := beq_false_of_ne heq
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hqp : q < p
    · simp only [hqp, ↓reduceIte]
      set a := p - q
      set b := p + q
      have hb : 0 < b := by omega
      have h5 : 5 * a ≤ b := by omega
      have hratio : (a : ℝ) / b ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
        exact_mod_cast (by omega : a * 5 ≤ 1 * b)
      have hat := atanhPoly_le_log_and_log_le 7 (c := (1 : ℝ) / 5) (x := (a : ℝ) / b)
        (by norm_num) (by norm_num) (by positivity) hratio
      have hfrac : (1 + (a : ℝ) / b) / (1 - (a : ℝ) / b) = (p : ℝ) / q := by
        have ha_cast : (a : ℝ) = (p : ℝ) - (q : ℝ) := by
          simp only [a]; rw [Nat.cast_sub (le_of_lt hqp)]
        have hb_cast : (b : ℝ) = (p : ℝ) + (q : ℝ) := by simp only [b]; push_cast; ring
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hne1 : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
        have hsub_ne : 1 - ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) ≠ 0 := by
          rw [sub_ne_zero]; intro h
          have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
          have := (eq_div_iff hne1).mp h; linarith
        rw [ha_cast, hb_cast, div_eq_div_iff hsub_ne hq_ne]
        field_simp [hne1]
        ring
      rw [hfrac] at hat
      have hspec := atanhPosLoop_spec a b hb 7 0 0 0
      have hpoly : atanhPoly 7 ((a : ℝ) / b) =
          ∑ j ∈ Finset.range 7, 2 * ((a : ℝ) / b) ^ (2 * (0 + j) + 1) / (2 * ((0 + j : ℕ) : ℝ) + 1) := by
        simp [atanhPoly]
      set r := atanhPosLoop (a * a) (b * b) 7 1 a b 0 0
      have hspec' : (r.1 : ℝ) ≤ (SCALE : ℝ) * atanhPoly 7 ((a : ℝ) / b) ∧
          (SCALE : ℝ) * atanhPoly 7 ((a : ℝ) / b) ≤ (r.2 : ℝ) := by
        dsimp only at hspec
        rw [hpoly]
        simpa [r] using hspec
      have ht := htail_bound hb h5
      constructor
      · rw [div_le_iff₀ hs]; push_cast; nlinarith [hat.1, hspec'.1]
      · rw [le_div_iff₀ hs]; push_cast; nlinarith [hat.2, hspec'.2, ht]
    · simp only [hqp, ↓reduceIte]
      have hpq : p < q := by omega
      set a := q - p
      set b := p + q
      have hb : 0 < b := by omega
      have h5 : 5 * a ≤ b := by omega
      have hratio : (a : ℝ) / b ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
        exact_mod_cast (by omega : a * 5 ≤ 1 * b)
      have hat := atanhPoly_le_log_and_log_le 7 (c := (1 : ℝ) / 5) (x := (a : ℝ) / b)
        (by norm_num) (by norm_num) (by positivity) hratio
      have hfrac : (1 + (a : ℝ) / b) / (1 - (a : ℝ) / b) = (q : ℝ) / p := by
        have ha_cast : (a : ℝ) = (q : ℝ) - (p : ℝ) := by
          simp only [a]; rw [Nat.cast_sub (le_of_lt hpq)]
        have hb_cast : (b : ℝ) = (p : ℝ) + (q : ℝ) := by simp only [b]; push_cast; ring
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        have hne1 : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
        have hsub_ne : 1 - ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + (q : ℝ)) ≠ 0 := by
          rw [sub_ne_zero]; intro h
          have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
          have := (eq_div_iff hne1).mp h; linarith
        rw [ha_cast, hb_cast, div_eq_div_iff hsub_ne hp_ne]
        field_simp [hne1]
        ring
      rw [hfrac] at hat
      have hlog_neg : Real.log ((p : ℝ) / q) = -Real.log ((q : ℝ) / p) := by
        rw [Real.log_div (by exact_mod_cast hp.ne') (by exact_mod_cast hq.ne'),
            Real.log_div (by exact_mod_cast hq.ne') (by exact_mod_cast hp.ne')]
        ring
      have hspec := atanhPosLoop_spec a b hb 7 0 0 0
      have hpoly : atanhPoly 7 ((a : ℝ) / b) =
          ∑ j ∈ Finset.range 7, 2 * ((a : ℝ) / b) ^ (2 * (0 + j) + 1) / (2 * ((0 + j : ℕ) : ℝ) + 1) := by
        simp [atanhPoly]
      set r := atanhPosLoop (a * a) (b * b) 7 1 a b 0 0
      have hspec' : (r.1 : ℝ) ≤ (SCALE : ℝ) * atanhPoly 7 ((a : ℝ) / b) ∧
          (SCALE : ℝ) * atanhPoly 7 ((a : ℝ) / b) ≤ (r.2 : ℝ) := by
        dsimp only at hspec
        rw [hpoly]
        simpa [r] using hspec
      have ht := htail_bound hb h5
      rw [hlog_neg]
      constructor
      · rw [div_le_iff₀ hs]; push_cast; nlinarith [hat.2, hspec'.2, ht]
      · rw [le_div_iff₀ hs]; push_cast; nlinarith [hat.1, hspec'.1]

/-- Pure-kernel witness-free `lnBounds` using structural fuel `64` (exact for all `1 ≤ m < 2^64`). -/
def findPow2 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, k, p2 => (k, p2)
  | f + 1, m, k, p2 => if p2 * 2 ≤ m then findPow2 f m (k + 1) (p2 * 2) else (k, p2)

lemma findPow2_spec : ∀ (f m k p2 : ℕ), p2 = 2 ^ k → p2 ≤ m → m < 2 ^ (k + f + 1) →
    let res := findPow2 f m k p2
    res.2 = 2 ^ res.1 ∧ res.2 ≤ m ∧ m < 2 * res.2 := by
  intro f
  induction f with
  | zero =>
    intro m k p2 hp2 hle hlt
    dsimp only [findPow2]
    refine ⟨hp2, hle, ?_⟩
    rw [hp2]
    have : 2 ^ (k + 0 + 1) = 2 * 2 ^ k := by rw [add_zero, pow_succ']
    omega
  | succ f ih =>
    intro m k p2 hp2 hle hlt
    dsimp only [findPow2]
    split_ifs with h
    · have hp2' : p2 * 2 = 2 ^ (k + 1) := by rw [hp2, pow_succ]
      have hlt' : m < 2 ^ ((k + 1) + f + 1) := by
        have : (k + 1) + f + 1 = k + (f + 1) + 1 := by omega
        rwa [this]
      exact ih m (k + 1) (p2 * 2) hp2' h hlt'
    · refine ⟨hp2, hle, by omega⟩

def lnBounds (m : ℕ) : ℤ × ℤ :=
  if m ≤ 1 then (0, 0)
  else
    let kp := findPow2 80 m 0 1
    let k := kp.1
    let p2 := kp.2
    if 3 * m ≤ 4 * p2 then
      let r := atanhRatioBounds m p2
      ((k : ℤ) * LN2_LO + r.1, (k : ℤ) * LN2_HI + r.2)
    else
      let r := atanhRatioBounds m (p2 * 2)
      (((k + 1 : ℕ) : ℤ) * LN2_LO + r.1, ((k + 1 : ℕ) : ℤ) * LN2_HI + r.2)

lemma lnBounds_spec {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 81) :
    ((lnBounds m).1 : ℝ) / (SCALE : ℝ) ≤ Real.log (m : ℝ) ∧
    Real.log (m : ℝ) ≤ ((lnBounds m).2 : ℝ) / (SCALE : ℝ) := by
  unfold lnBounds
  by_cases hle1 : m ≤ 1
  · have hm : m = 1 := by omega
    subst hm
    simp
  · simp only [hle1, ↓reduceIte]
    have hm_pos : 0 < m := by omega
    have hfp := findPow2_spec 80 m 0 1 rfl hm1 (by simpa using hm2)
    set kp := findPow2 80 m 0 1
    set k := kp.1
    set p2 := kp.2
    have hp2_eq : p2 = 2 ^ k := hfp.1
    have hp2_le : p2 ≤ m := hfp.2.1
    have hm_lt : m < 2 * p2 := hfp.2.2
    have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
    have hln2 := ln2_bounds
    have hs := scale_pos
    split_ifs with h34
    · have hat := atanhRatioBounds_spec hm_pos hp2_pos (by omega) h34
      have hlog_eq : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / p2) := by
        rw [Real.log_div (by exact_mod_cast hm_pos.ne') (by exact_mod_cast hp2_pos.ne')]
        have : Real.log (p2 : ℝ) = (k : ℝ) * Real.log 2 := by
          rw [hp2_eq]; push_cast; rw [Real.log_pow]
        linarith
      rw [hlog_eq]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      constructor
      · push_cast; rw [add_div, mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hln2.1 hk_nn, hat.1]
      · push_cast; rw [add_div, mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hln2.2 hk_nn, hat.2]
    · have hat := atanhRatioBounds_spec hm_pos (by omega : 0 < p2 * 2) (by omega) (by omega)
      have hlog_eq : Real.log (m : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (p2 * 2 : ℕ)) := by
        rw [Real.log_div (by exact_mod_cast hm_pos.ne') (by exact_mod_cast (by omega : p2 * 2 ≠ 0))]
        have : Real.log ((p2 * 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          have : p2 * 2 = 2 ^ (k + 1) := by rw [hp2_eq, pow_succ]
          rw [this]; push_cast; rw [Real.log_pow]; push_cast; ring
        linarith
      rw [hlog_eq]
      push_cast at hat
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor
      · push_cast; rw [add_div, mul_div_assoc]
        have := mul_le_mul_of_nonneg_left hln2.1 hk_nn
        push_cast at this
        linarith [hat.1]
      · push_cast; rw [add_div, mul_div_assoc]
        have := mul_le_mul_of_nonneg_left hln2.2 hk_nn
        push_cast at this
        linarith [hat.2]

/-! ## Part 2: Robbins (1955) Upper Bound & Superfactorial Lower Bound (Pure Mathlib) -/

/-- **Robbins (1955) Upper Bound** on `log (n!)` for all `n ≥ 1`, derived directly from
Mathlib's `Stirling.log_stirlingSeq_sdiff_le` and `Stirling.tendsto_stirlingSeq_sqrt_pi`. -/
theorem robbins_log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log n - n + Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have htel : ∀ M : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) ≤
        1 / (12 * (n : ℝ)) := by
    intro M
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range M, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have hs := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
      have hpos1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have heq : g k - g (k + 1) = 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
        simp only [g]
        push_cast
        field_simp [ne_of_gt hpos, ne_of_gt hpos1]
        ring
      have hfk : f (k + 1) = Real.log (Stirling.stirlingSeq (n + k + 1)) := by
        simp only [f, Nat.add_assoc]
      rw [hfk, heq]
      exact hs
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hgM : 0 ≤ g M := by positivity
    simp only [f, g, add_zero] at hsum
    linarith
  have htend : Filter.Tendsto (fun M : ℕ => Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + M))) Filter.atTop
      (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Filter.Tendsto (fun M : ℕ => Stirling.stirlingSeq (n + M)) Filter.atTop
        (nhds (Real.sqrt Real.pi)) := by
      have hc := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n)
      refine hc.congr fun M => ?_
      simp [add_comm]
    have h2 := (Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp h1
    exact tendsto_const_nhds.sub h2
  have hlim : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) :=
    le_of_tendsto htend (Filter.Eventually.of_forall htel)
  rw [Stirling.log_stirlingSeq_formula n] at hlim
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_div : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := Real.log_sqrt Real.pi_pos.le
  have hlog_2pin : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * (n : ℝ)) + Real.log Real.pi := by
    rw [show (2 : ℝ) * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
        Real.log_mul (by positivity) Real.pi_pos.ne']
  rw [hlog_div, hlog_sqrt] at hlim
  rw [hlog_2pin]
  linarith

/-- Elementary inequality `log(1 + t) ≤ t * (2 + t) / (2 * (1 + t))` for all `t ≥ 0`. -/
lemma log_one_add_le_rational {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  set h : ℝ → ℝ := fun s => s * (2 + s) / (2 * (1 + s)) - Real.log (1 + s)
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt h (s ^ 2 / (2 * (1 + s) ^ 2)) s := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have hnum : HasDerivAt (fun u : ℝ => u * (2 + u)) (2 + 2 * s) s := by
      have h1 : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun u : ℝ => 2 + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add (2 : ℝ)
      have hm := h1.mul h2
      convert hm using 1
      ring
    have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 s := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add (1 : ℝ)
      have hm := h1.const_mul (2 : ℝ)
      convert hm using 1
      ring
    have hq := hnum.div hden (by positivity)
    have hl : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log (ne_of_gt hs1)
    refine (hq.sub hl).congr_deriv ?_
    have hne : 1 + s ≠ 0 := ne_of_gt hs1
    field_simp [hne]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).deriv]
      positivity
  have h0le := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hh0 : h 0 = 0 := by simp [h]
  linarith

/-- Elementary inductive lower bound on `∑ m ∈ Icc 1 L, (m + 1/2) * log m`. -/
lemma sum_weighted_log_ge (L : ℕ) (hL : 1 ≤ L) :
    (L : ℝ) * ((L : ℝ) + 2) / 2 * Real.log L - (L : ℝ) ^ 2 / 4 - (L : ℝ) / 2 + 1 / 4 ≤
      ∑ m ∈ Finset.Icc 1 L, ((m : ℝ) + 1 / 2) * Real.log m := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one]
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog_step : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ (2 * (k : ℝ) + 3) / (2 * (k : ℝ) * ((k : ℝ) + 2)) := by
      have h1 : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
        field_simp [ne_of_gt hk_pos]
      rw [h1]
      have hle1 := log_one_add_le_rational (t := 1 / (k : ℝ)) (by positivity)
      have hle2 : (1 / (k : ℝ)) * (2 + 1 / (k : ℝ)) / (2 * (1 + 1 / (k : ℝ))) =
          (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
      have hle3 : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤
          (2 * (k : ℝ) + 3) / (2 * (k : ℝ) * ((k : ℝ) + 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hlog_diff : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤
        (2 * (k : ℝ) + 3) / (2 * (k : ℝ) * ((k : ℝ) + 2)) := by
      rwa [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
    have hmul : ((k : ℝ) * ((k : ℝ) + 2) / 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤
        (2 * (k : ℝ) + 3) / 4 := by
      have h := mul_le_mul_of_nonneg_left hlog_diff (show (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 2) / 2 by positivity)
      have heq : ((k : ℝ) * ((k : ℝ) + 2) / 2) * ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) * ((k : ℝ) + 2))) =
          (2 * (k : ℝ) + 3) / 4 := by
        have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hne2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
        norm_num
      linarith
    push_cast
    linarith

/-- **Superfactorial Lower Bound** (for all `L ≥ 1`, pure Mathlib):
`∑_{m=1}^L log(m!) ≥ (L(L+2)/2) log L - (3/4) L^2 + ((1/2) log(2π) - 1) L + 1/4`. -/
theorem superfactorial_log_ge {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * ((L : ℝ) + 2) / 2 * Real.log L - 3 / 4 * (L : ℝ) ^ 2 +
      (Real.log (2 * Real.pi) / 2 - 1) * (L : ℝ) + 1 / 4 ≤
      ∑ m ∈ Finset.Icc 1 L, Real.log (m.factorial : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc 1 L,
      ((m : ℝ) + 1 / 2) * Real.log m - (m : ℝ) + Real.log (2 * Real.pi) / 2 ≤
        Real.log (m.factorial : ℝ) := by
    intro m hm
    have hm1 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
    have h := Stirling.le_log_factorial_stirling hm1
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hsum_id : ∑ m ∈ Finset.Icc 1 L, (m : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ m ∈ Finset.Icc 1 L, m = L * (L + 1) := by
      have : ∑ m ∈ Finset.Icc 1 L, m = ∑ m ∈ Finset.range (L + 1), m := by
        rw [Finset.sum_range_succ', add_zero]
        have h1 : Finset.Icc 1 L = (Finset.range L).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; omega
        rw [h1, Finset.sum_map]
        rfl
      rw [this, mul_comm, Finset.sum_range_id_mul_two (L + 1)]
      simp [Nat.mul_comm]
    have hreal : (2 : ℝ) * ∑ m ∈ Finset.Icc 1 L, (m : ℝ) = (L : ℝ) * ((L : ℝ) + 1) := by
      have hcast : ((2 * ∑ m ∈ Finset.Icc 1 L, m : ℕ) : ℝ) = ((L * (L + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      exact hcast
    linarith
  have hcard : (Finset.Icc 1 L).card = L := by simp
  have hsplit : ∑ m ∈ Finset.Icc 1 L, (((m : ℝ) + 1 / 2) * Real.log m - (m : ℝ) + Real.log (2 * Real.pi) / 2) =
      (∑ m ∈ Finset.Icc 1 L, ((m : ℝ) + 1 / 2) * Real.log m) - (∑ m ∈ Finset.Icc 1 L, (m : ℝ)) +
      (L : ℝ) * (Real.log (2 * Real.pi) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsplit, hsum_id] at hsum
  have hw := sum_weighted_log_ge L hL
  linarith

/-! ## Part 3: Pure-Kernel Trial-Division Primality & Sparse Prime-Chain Verifier -/

/-- All 119 primes `≤ 653` (covering `√n` for all `n ≤ 653^2 = 426,409 > 420,000`). -/
def smallPrimes653 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653]

/-- Verify that every `d ∈ [lo, lo + count)` is either in `smallPrimes653` or divisible by a smaller element of `smallPrimes653`. -/
def checkPrimeTableComplete (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      let ok := smallPrimes653.any (fun q => q == lo || (q < lo && lo % q == 0))
      if ok then checkPrimeTableComplete (lo + 1) n else false

private lemma checkPrimeTableComplete_sound :
    ∀ (n lo : ℕ), checkPrimeTableComplete lo n = true →
      ∀ d, lo ≤ d → d < lo + n → d.Prime → d ∈ smallPrimes653 := by
  intro n
  induction n with
  | zero => intro lo _ d h1 h2; omega
  | succ n ih =>
    intro lo hchk d h1 h2 hd
    unfold checkPrimeTableComplete at hchk
    dsimp only at hchk
    split_ifs at hchk with hok
    · by_cases hdeq : d = lo
      · subst hdeq
        rw [List.any_eq_true] at hok
        rcases hok with ⟨q, hq_mem, hq_cond⟩
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hq_cond
        rcases hq_cond with rfl | ⟨hq_lt, hq_mod⟩
        · exact hq_mem
        · have hq_dvd : q ∣ d := Nat.dvd_of_mod_eq_zero hq_mod
          have hq_ge2 : 2 ≤ q := by
            -- every element in smallPrimes653 is ≥ 2
            have hall : smallPrimes653.all (fun x => decide (2 ≤ x)) = true := by decide
            rw [List.all_eq_true] at hall
            exact of_decide_eq_true (hall q hq_mem)
          rcases hd.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl <;> omega
      · exact ih (lo + 1) hchk d (by omega) (by omega) hd

private lemma primeTable_c1 : checkPrimeTableComplete 2 60 = true := by decide
private lemma primeTable_c2 : checkPrimeTableComplete 62 60 = true := by decide
private lemma primeTable_c3 : checkPrimeTableComplete 122 60 = true := by decide
private lemma primeTable_c4 : checkPrimeTableComplete 182 60 = true := by decide
private lemma primeTable_c5 : checkPrimeTableComplete 242 60 = true := by decide
private lemma primeTable_c6 : checkPrimeTableComplete 302 60 = true := by decide
private lemma primeTable_c7 : checkPrimeTableComplete 362 60 = true := by decide
private lemma primeTable_c8 : checkPrimeTableComplete 422 60 = true := by decide
private lemma primeTable_c9 : checkPrimeTableComplete 482 60 = true := by decide
private lemma primeTable_c10 : checkPrimeTableComplete 542 60 = true := by decide
private lemma primeTable_c11 : checkPrimeTableComplete 602 52 = true := by decide

lemma mem_smallPrimes653_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 653) :
    q ∈ smallPrimes653 := by
  have h2 := hq.two_le
  by_cases h1 : q < 62
  · exact checkPrimeTableComplete_sound 60 2 primeTable_c1 q h2 h1 hq
  · by_cases h2' : q < 122
    · exact checkPrimeTableComplete_sound 60 62 primeTable_c2 q (by omega) h2' hq
    · by_cases h3 : q < 182
      · exact checkPrimeTableComplete_sound 60 122 primeTable_c3 q (by omega) h3 hq
      · by_cases h4 : q < 242
        · exact checkPrimeTableComplete_sound 60 182 primeTable_c4 q (by omega) h4 hq
        · by_cases h5 : q < 302
          · exact checkPrimeTableComplete_sound 60 242 primeTable_c5 q (by omega) h5 hq
          · by_cases h6 : q < 362
            · exact checkPrimeTableComplete_sound 60 302 primeTable_c6 q (by omega) h6 hq
            · by_cases h7 : q < 422
              · exact checkPrimeTableComplete_sound 60 362 primeTable_c7 q (by omega) h7 hq
              · by_cases h8 : q < 482
                · exact checkPrimeTableComplete_sound 60 422 primeTable_c8 q (by omega) h8 hq
                · by_cases h9 : q < 542
                  · exact checkPrimeTableComplete_sound 60 482 primeTable_c9 q (by omega) h9 hq
                  · by_cases h10 : q < 602
                    · exact checkPrimeTableComplete_sound 60 542 primeTable_c10 q (by omega) h10 hq
                    · exact checkPrimeTableComplete_sound 52 602 primeTable_c11 q (by omega) (by omega) hq

def sp653_1 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
def sp653_2 : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
def sp653_3 : List ℕ :=
  [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463]
def sp653_4 : List ℕ :=
  [467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653]

/-- Pure-kernel trial division check for primality of any `p ≤ 426,409 = 653^2`. -/
def checkNoSmallDiv (p : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => if p < q * q then true else if p % q == 0 then false else checkNoSmallDiv p qs

def isPrimeFast (p : ℕ) : Bool :=
  2 ≤ p && p ≤ 426409 &&
  checkNoSmallDiv p sp653_1 && checkNoSmallDiv p sp653_2 &&
  checkNoSmallDiv p sp653_3 && checkNoSmallDiv p sp653_4

private lemma checkNoSmallDiv_sound (p : ℕ) :
    ∀ (qs : List ℕ), qs.Pairwise (· ≤ ·) → checkNoSmallDiv p qs = true →
      ∀ q ∈ qs, q * q ≤ p → p % q ≠ 0 := by
  intro qs
  induction qs with
  | nil => intro _ _ q hq; cases hq
  | cons a qs ih =>
    intro hpair hchk q hq hsq
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨ha_le, hqs_pair⟩
    unfold checkNoSmallDiv at hchk
    split_ifs at hchk with hlt hmod
    · rcases List.mem_cons.mp hq with rfl | hmem
      · omega
      · have hle : a ≤ q := ha_le q hmem
        have : a * a ≤ q * q := Nat.mul_le_mul hle hle
        omega
    · rcases List.mem_cons.mp hq with rfl | hmem
      · intro h0; exact hmod (beq_iff_eq.mpr h0)
      · exact ih hqs_pair hchk q hmem hsq

private lemma sp653_1_pw : sp653_1.Pairwise (· ≤ ·) := by decide
private lemma sp653_2_pw : sp653_2.Pairwise (· ≤ ·) := by decide
private lemma sp653_3_pw : sp653_3.Pairwise (· ≤ ·) := by decide
private lemma sp653_4_pw : sp653_4.Pairwise (· ≤ ·) := by decide
private lemma smallPrimes653_split :
    smallPrimes653 = sp653_1 ++ (sp653_2 ++ (sp653_3 ++ sp653_4)) := by decide

theorem prime_of_isPrimeFast {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hp2, hpmax⟩, h1⟩, h2⟩, h3⟩, h4⟩
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using hsq
  have hmf_le : p.minFac ≤ 653 := by
    by_contra hgt
    have : 654 * 654 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmem := mem_smallPrimes653_of_prime hmf_prime hmf_le
  rw [smallPrimes653_split, List.mem_append, List.mem_append, List.mem_append] at hmem
  have hmod0 : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hmem with hm1 | hm2 | hm3 | hm4
  · exact checkNoSmallDiv_sound p sp653_1 sp653_1_pw h1 p.minFac hm1 hmf_sq hmod0
  · exact checkNoSmallDiv_sound p sp653_2 sp653_2_pw h2 p.minFac hm2 hmf_sq hmod0
  · exact checkNoSmallDiv_sound p sp653_3 sp653_3_pw h3 p.minFac hm3 hmf_sq hmod0
  · exact checkNoSmallDiv_sound p sp653_4 sp653_4_pw h4 p.minFac hm4 hmf_sq hmod0

/-- Check that a list of primes forms a valid stepping-stone chain with step `≤ gap`
and every element verified prime via `isPrimeFast`. -/
def checkPrimeChain (gap : ℕ) : List ℕ → Bool
  | [] => true
  | [p] => isPrimeFast p
  | p :: q :: rest => isPrimeFast p && decide (p ≤ q ∧ q ≤ p + gap) && checkPrimeChain gap (q :: rest)

lemma checkPrimeChain_sound (gap : ℕ) (hgap : 1 ≤ gap) :
    ∀ (ps : List ℕ) (first last : ℕ),
      ps ≠ [] → ps.head? = some first → ps.getLast? = some last →
      checkPrimeChain gap ps = true →
      ∀ n : ℕ, first ≤ n → n ≤ last → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + gap := by
  intro ps
  induction ps with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons a rest ih =>
    intro first last _ hhead hlast hchk n hn1 hn2
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      unfold checkPrimeChain at hchk
      exact ⟨a, prime_of_isPrimeFast hchk, by omega, by omega⟩
    | cons b tail =>
      unfold checkPrimeChain at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨ha_chk, hab_le, hab_gap⟩, hrest_chk⟩
      have ha_prime := prime_of_isPrimeFast ha_chk
      by_cases hnb : n < b
      · exact ⟨a, ha_prime, hn1, by omega⟩
      · have hlast' : (b :: tail).getLast? = some last := by
          simpa [List.getLast?_cons_cons] using hlast
        exact ih b last (List.cons_ne_nil b tail) rfl hlast' hrest_chk n (by omega) hn2

/-! ## Section: T1_BarycentricTriangle.lean -/

/-!
# T1: Carry-Propagation Barycentric Triangle Decomposition (`L2.1`), Master Triangle-Binomial Divisibility (`L2.2`), and Prime-in-`(n - i, n]` Exclusion (`L2.4`)

Unified across BOTH weak mode (`B = i`, prime `p ≥ i`) and strict mode (`B = i + 1`, prime `p > i`).
100% pure stock-Mathlib, pure-kernel formalization (standard Lean axioms only).
-/

/-- Unified counterexample predicate parameterized by threshold `B`:
- `B = i`: weak `erdos_699` counterexample (no prime `p ≥ i` divides `gcd(C(n, i), C(n, j))`).
- `B = i + 1`: strict `erdos_szekeres_strengthening` counterexample (no prime `p > i` divides the gcd). -/
def IsCounterexampleAt (B n i j : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧ j ≤ n / 2 ∧
  ∀ p : ℕ, p.Prime → B ≤ p → ¬ (p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j))

/-- The `< B`-smooth part of `m`: product of `p ^ v_p(m)` over primes `p < B`. -/
def smoothPart (B m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· < B), p ^ m.factorization p

/-- The `≥ B`-rough part of `m`: product of `p ^ v_p(m)` over primes `p ≥ B`. -/
def roughPart (B m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < B), p ^ m.factorization p

/-- The `≥ B`-rough part of `C(n, i) / gcd(C(n, i), C(n, j))`:
equals `D_{≥ i}` when `B = i` and `D_{> i}` when `B = i + 1`. -/
def roughQuot (B n i j : ℕ) : ℕ :=
  roughPart B (Nat.choose n i / Nat.gcd (Nat.choose n i) (Nat.choose n j))

/-- Superfactorial `G(L) = ∏_{m=1}^L m!` (with `G(0) = 1`). -/
def superfactorial (L : ℕ) : ℕ :=
  ∏ m ∈ Finset.Icc 1 L, m.factorial

lemma superfactorial_pos (L : ℕ) : 0 < superfactorial L := by
  unfold superfactorial
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => Nat.factorial_ne_zero m)

lemma descFactorial_eq_prod_range (n k : ℕ) :
    n.descFactorial k = ∏ t ∈ Finset.range k, (n - t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih]

lemma prime_dvd_factorial_iff {p k : ℕ} (hp : p.Prime) : p ∣ k.factorial ↔ p ≤ k := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.dvd_one]
    exact ⟨fun h => absurd h hp.ne_one, fun h => absurd h (by have := hp.two_le; omega)⟩
  | succ k ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos k) h
      · omega
    · intro h
      by_cases hle : p ≤ k
      · exact Or.inr hle
      · have heq : p = k + 1 := by omega
        exact Or.inl (heq ▸ dvd_rfl)

lemma prime_dvd_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
    exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

lemma factorization_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} (p : ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization p = ∑ x ∈ s, (f x).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 hprod0,
        Finsupp.add_apply, ih hs0]

lemma factorization_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ f q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact pow_ne_zero _ (hs' q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ ha_prime.ne_zero) hprod_ne]
    simp only [Finsupp.add_apply, ha_prime.factorization_pow, Finsupp.single_apply, ih hs',
      Finset.mem_insert]
    by_cases hpa : a = p
    · subst hpa; simp [ha]
    · have hne : p ≠ a := Ne.symm hpa
      simp [hpa, hne]

lemma smoothPart_mul_roughPart {B m : ℕ} (hm : m ≠ 0) :
    smoothPart B m * roughPart B m = m := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this

lemma smoothPart_pos {B m : ℕ} (hm : m ≠ 0) : 0 < smoothPart B m := by
  have h := smoothPart_mul_roughPart (B := B) hm
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; exact hm h.symm

lemma roughPart_pos {B m : ℕ} (hm : m ≠ 0) : 0 < roughPart B m := by
  have h := smoothPart_mul_roughPart (B := B) hm
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; exact hm h.symm

lemma factorization_smoothPart {B m p : ℕ} :
    (smoothPart B m).factorization p = if p < B then m.factorization p else 0 := by
  unfold smoothPart
  rw [factorization_prod_prime_pow]
  · simp only [Finset.mem_filter, Nat.mem_primeFactors]
    by_cases hlt : p < B
    · by_cases hmem : p.Prime ∧ p ∣ m ∧ m ≠ 0
      · simp [hlt, hmem]
      · simp only [hlt, hmem, and_true, ↓reduceIte]
        by_cases hm0 : m = 0
        · simp [hm0]
        · by_cases hp : p.Prime
          · exact (Nat.factorization_eq_zero_of_not_dvd fun hd => hmem ⟨hp, hd, hm0⟩).symm
          · exact (Nat.factorization_eq_zero_of_not_prime m hp).symm
    · simp [hlt]
  · intro q hq
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma factorization_roughPart {B m p : ℕ} :
    (roughPart B m).factorization p = if B ≤ p then m.factorization p else 0 := by
  unfold roughPart
  rw [factorization_prod_prime_pow]
  · simp only [Finset.mem_filter, Nat.mem_primeFactors, not_lt]
    by_cases hge : B ≤ p
    · by_cases hmem : p.Prime ∧ p ∣ m ∧ m ≠ 0
      · simp [hge, hmem]
      · simp only [hge, hmem, and_true, ↓reduceIte]
        by_cases hm0 : m = 0
        · simp [hm0]
        · by_cases hp : p.Prime
          · exact (Nat.factorization_eq_zero_of_not_dvd fun hd => hmem ⟨hp, hd, hm0⟩).symm
          · exact (Nat.factorization_eq_zero_of_not_prime m hp).symm
    · simp [hge]
  · intro q hq
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma roughQuot_pos {B n i j : ℕ} (hin : i ≤ n) : 0 < roughQuot B n i j := by
  unfold roughQuot
  have hni : 0 < Nat.choose n i := Nat.choose_pos hin
  have hdvd : Nat.gcd (Nat.choose n i) (Nat.choose n j) ∣ Nat.choose n i := Nat.gcd_dvd_left _ _
  have hq_ne : Nat.choose n i / Nat.gcd (Nat.choose n i) (Nat.choose n j) ≠ 0 := by
    intro h0
    have hmul := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at hmul
    omega
  exact roughPart_pos hq_ne

lemma factorization_roughQuot {B n i j p : ℕ} (hin : i ≤ n) (hjn : j ≤ n) :
    (roughQuot B n i j).factorization p =
      if B ≤ p then (Nat.choose n i).factorization p - (Nat.choose n j).factorization p else 0 := by
  unfold roughQuot
  rw [factorization_roughPart]
  split_ifs with hge
  · have hni_ne : Nat.choose n i ≠ 0 := (Nat.choose_pos hin).ne'
    have hnj_ne : Nat.choose n j ≠ 0 := (Nat.choose_pos hjn).ne'
    have hdvd : Nat.gcd (Nat.choose n i) (Nat.choose n j) ∣ Nat.choose n i := Nat.gcd_dvd_left _ _
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_gcd hni_ne hnj_ne]
    simp only [Finsupp.inf_apply]
    omega
  · rfl

lemma roughQuot_eq_roughPart_of_counterexample {B n i j : ℕ} (h : IsCounterexampleAt B n i j) :
    roughQuot B n i j = roughPart B (Nat.choose n i) := by
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hin : i ≤ n := by omega
  have hjn' : j ≤ n := by omega
  have hpos1 : roughQuot B n i j ≠ 0 := (roughQuot_pos hin).ne'
  have hpos2 : roughPart B (Nat.choose n i) ≠ 0 := (roughPart_pos (Nat.choose_pos hin).ne').ne'
  apply Nat.eq_of_factorization_eq hpos1 hpos2
  intro p
  rw [factorization_roughQuot hin hjn', factorization_roughPart]
  split_ifs with hge
  · by_cases hp : p.Prime
    · by_cases hpi : p ∣ Nat.choose n i
      · have hnj_ndvd : ¬ (p ∣ Nat.choose n j) := fun hpj =>
          hno p hp hge (Nat.dvd_gcd hpi hpj)
        rw [Nat.factorization_eq_zero_of_not_dvd hnj_ndvd, Nat.sub_zero]
      · rw [Nat.factorization_eq_zero_of_not_dvd hpi, Nat.zero_sub]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_sub]
  · rfl

/-! ## Lemma `L2.4`: Prime-in-`(n - i, n]` Exclusion -/

/-- **Lemma `L2.4` (Prime-in-`(n - i, n]` Exclusion):**
Any prime `p ∈ (n - i, n]` satisfies `i < p` and `p ∣ Nat.gcd (n.choose i) (n.choose j)`. -/
theorem L2_4_prime_in_interval_dvd_gcd {n i j p : ℕ}
    (_hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hp : p.Prime) (hlo : n - i < p) (hhi : p ≤ n) :
    i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  have hip : i < p := by omega
  have hjp : j < p := by omega
  have hnj_lt : n - j < p := by omega
  have hdvd_n : p ∣ n.factorial := Nat.dvd_factorial hp.pos hhi
  have hdvd_choose : ∀ {k : ℕ}, k ≤ n → k < p → n - k < p → p ∣ Nat.choose n k := by
    intro k hkn hkp hnk
    have heq : Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hkn
      linarith
    have hdvd_prod : p ∣ Nat.choose n k * (k.factorial * (n - k).factorial) := heq.symm ▸ hdvd_n
    have hnd1 : ¬ (p ∣ k.factorial) := by
      rw [prime_dvd_factorial_iff hp]; omega
    have hnd2 : ¬ (p ∣ (n - k).factorial) := by
      rw [prime_dvd_factorial_iff hp]; omega
    rcases hp.dvd_mul.mp hdvd_prod with h1 | h2
    · exact h1
    · rcases hp.dvd_mul.mp h2 with h2a | h2b
      · exact absurd h2a hnd1
      · exact absurd h2b hnd2
  exact ⟨hip, Nat.dvd_gcd (hdvd_choose (by omega) hip hlo) (hdvd_choose (by omega) hjp hnj_lt)⟩

/-- Contrapositive form of `L2.4`: a counterexample at threshold `B ≤ i + 1` forbids any prime in `(n - i, n]`. -/
theorem L2_4_no_prime_in_interval {B n i j : ℕ} (h : IsCounterexampleAt B n i j) (hB : B ≤ i + 1) :
    ∀ p : ℕ, p.Prime → n - i < p → p ≤ n → False := by
  rcases h with ⟨hi, hij, hjn, hno⟩
  intro p hp hlo hhi
  obtain ⟨hip, hdvd⟩ := L2_4_prime_in_interval_dvd_gcd hi hij hjn hp hlo hhi
  exact hno p hp (by omega) hdvd

/-! ## Lemma `L2.1`: Carry-Propagation Barycentric Triangle Decomposition -/

/-- Kummer's theorem written in `n % p^r < k % p^r` indicator form. -/
lemma factorization_choose_eq_card_mod_lt {p n k b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hb : Nat.log p n < b) :
    (Nat.choose n k).factorization p =
      ((Finset.Ico 1 b).filter (fun r => n % p ^ r < k % p ^ r)).card := by
  rw [Nat.factorization_choose hp hkn hb]
  congr 1
  ext r
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have hq : 0 < p ^ r := pow_pos hp.pos r
  set q := p ^ r
  set a := k % q
  set c := (n - k) % q
  have ha : a < q := Nat.mod_lt k hq
  have hc : c < q := Nat.mod_lt (n - k) hq
  have hmod_n : n % q = (a + c) % q := by
    have hn_eq : n = k + (n - k) := (Nat.add_sub_cancel' hkn).symm
    conv_lhs => rw [hn_eq]
    exact Nat.add_mod k (n - k) q
  rw [hmod_n]
  by_cases hsum : q ≤ a + c
  · have hlt : (a + c) % q = a + c - q := by
      have h1 : a + c - q < q := by omega
      have h2 : a + c = q + (a + c - q) := by omega
      conv_lhs => rw [h2, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt h1
    rw [hlt]
    exact ⟨fun _ => by omega, fun _ => hsum⟩
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h => absurd h hsum, fun h => by omega⟩

/-- **Lemma `L2.1` (Per-Prime Barycentric Triangle Cell):**
For any `2 ≤ i < j ≤ n / 2` and any prime `p ≥ i` with `m := v_p(C(n, i)) - v_p(C(n, j)) > 0`,
there exists a unique cell `(r, s, u)` with `r + s + u = i - 1` such that `p ^ (e - c)` (and in particular `p ^ m`,
since `e - c ≥ m`) divides all three of `j - r`, `n - j - s`, and `n - i + 1 + u`, where `t = r + s < i`
is the unique index in `[0, i)` with `p ∣ n - t`, `e = v_p(n - t)`, and `c = v_p(C(n, j))`. -/
theorem L2_1_barycentric_cell {n i j p : ℕ}
    (hi : 2 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hp : p.Prime) (hip : i ≤ p)
    (hm : 0 < (Nat.choose n i).factorization p - (Nat.choose n j).factorization p) :
    ∃ r s u e : ℕ,
      r + s + u = i - 1 ∧
      (Nat.choose n j).factorization p < e ∧
      (Nat.choose n i).factorization p - (Nat.choose n j).factorization p ≤
        e - (Nat.choose n j).factorization p ∧
      p ^ (e - (Nat.choose n j).factorization p) ∣ (j - r) ∧
      p ^ (e - (Nat.choose n j).factorization p) ∣ (n - j - s) ∧
      p ^ (e - (Nat.choose n j).factorization p) ∣ (n - i + 1 + u) ∧
      r + s < i ∧
      e = (n - (r + s)).factorization p := by
  have hin : i ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have hvi_pos : 0 < (Nat.choose n i).factorization p := by omega
  have hni_ne : Nat.choose n i ≠ 0 := (Nat.choose_pos hin).ne'
  have hpdvd_cni : p ∣ Nat.choose n i := hp.dvd_iff_one_le_factorization hni_ne |>.mpr hvi_pos
  have hdesc_eq : n.descFactorial i = i.factorial * Nat.choose n i :=
    Nat.descFactorial_eq_factorial_mul_choose n i
  have hpdvd_desc : p ∣ ∏ t ∈ Finset.range i, (n - t) := by
    rw [← descFactorial_eq_prod_range, hdesc_eq]
    exact dvd_mul_of_dvd_right hpdvd_cni i.factorial
  obtain ⟨t, ht_mem, hpt⟩ := prime_dvd_finset_prod hp hpdvd_desc
  have hti : t < i := Finset.mem_range.mp ht_mem
  have hnt_pos : 0 < n - t := by omega
  -- Uniqueness of t in [0, i) with p ∣ n - t
  have ht_uniq : ∀ t' ∈ Finset.range i, t' ≠ t → ¬ (p ∣ n - t') := by
    intro t' ht' hne hpt'
    have ht'i : t' < i := Finset.mem_range.mp ht'
    by_cases hlt : t' < t
    · have hsub : (n - t') - (n - t) = t - t' := by omega
      have hdvd : p ∣ t - t' := hsub ▸ Nat.dvd_sub hpt' hpt
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub : (n - t) - (n - t') = t' - t := by omega
      have hdvd : p ∣ t' - t := hsub ▸ Nat.dvd_sub hpt hpt'
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Hence (n.descFactorial i).factorization p = (n - t).factorization p
  set e := (n - t).factorization p
  have hdesc_fac : (n.descFactorial i).factorization p = e := by
    rw [descFactorial_eq_prod_range, factorization_finset_prod]
    · rw [Finset.sum_eq_single t]
      · intro t' ht' hne
        exact Nat.factorization_eq_zero_of_not_dvd (ht_uniq t' ht' hne)
      · intro hnot; exact absurd ht_mem hnot
    · intro t' ht'
      have := Finset.mem_range.mp ht'
      omega
  have hfac_add : e = i.factorial.factorization p + (Nat.choose n i).factorization p := by
    have := congrArg (fun f => f p) (by
      rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero i) hni_ne] :
        (n.descFactorial i).factorization = i.factorial.factorization + (Nat.choose n i).factorization)
    simpa [hdesc_fac] using this
  set c := (Nat.choose n j).factorization p
  have hc_lt_e : c < e := by omega
  have hm_le_ec : (Nat.choose n i).factorization p - c ≤ e - c := by omega
  -- Prove j % p^(e - c) ≤ t by Kummer pigeonhole on levels [e - c, e]
  have hmod_le_t : j % p ^ (e - c) ≤ t := by
    by_contra hgt
    push Not at hgt
    have he_pos : 1 ≤ e := by omega
    have hpe_le_n : p ^ e ≤ n := by
      have hdvd : p ^ e ∣ n - t := Nat.ordProj_dvd (n - t) p
      exact le_trans (Nat.le_of_dvd hnt_pos hdvd) (Nat.sub_le n t)
    have he_le_log : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpe_le_n
    set b := Nat.log p n + 1
    have hc_eq := factorization_choose_eq_card_mod_lt (b := b) hp hjn_le (Nat.lt_succ_self _)
    have hsub : Finset.Icc (e - c) e ⊆ (Finset.Ico 1 b).filter (fun d => n % p ^ d < j % p ^ d) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      -- n % p^d = t because p^d ∣ (n - t) and t < p^d
      have hpd_dvd : p ^ d ∣ n - t := dvd_trans (Nat.pow_dvd_pow p hd.2) (Nat.ordProj_dvd (n - t) p)
      have ht_lt_pd : t < p ^ d := by
        have h1 : p ≤ p ^ d := Nat.le_self_pow (by omega) p
        omega
      have hn_mod : n % p ^ d = t := by
        obtain ⟨q, hq⟩ := hpd_dvd
        have hn_eq : n = p ^ d * q + t := by omega
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt_pd]
      -- j % p^(e - c) ≤ j % p^d because p^(e - c) ∣ p^d
      have hpec_le_jmod : j % p ^ (e - c) ≤ j % p ^ d := by
        have hdvd_pow : p ^ (e - c) ∣ p ^ d := Nat.pow_dvd_pow p hd.1
        rw [← Nat.mod_mod_of_dvd j hdvd_pow]
        exact Nat.mod_le (j % p ^ d) (p ^ (e - c))
      omega
    have hcard_le := Finset.card_le_card hsub
    rw [← hc_eq, Nat.card_Icc] at hcard_le
    omega
  set r := j % p ^ (e - c)
  set s := t - r
  set u := i - 1 - t
  have hrsu : r + s + u = i - 1 := by omega
  have hrs_eq : r + s = t := by omega
  have hdvd_j : p ^ (e - c) ∣ j - r := by
    have hdiv : j = p ^ (e - c) * (j / p ^ (e - c)) + r := (Nat.div_add_mod j (p ^ (e - c))).symm
    exact ⟨j / p ^ (e - c), by omega⟩
  have hdvd_nt : p ^ (e - c) ∣ n - t :=
    dvd_trans (Nat.pow_dvd_pow p (Nat.sub_le e c)) (Nat.ordProj_dvd (n - t) p)
  have hdvd_nj : p ^ (e - c) ∣ n - j - s := by
    have heq : (n - t) - (j - r) = n - j - s := by omega
    rw [← heq]
    exact Nat.dvd_sub hdvd_nt hdvd_j
  have hdvd_ni : p ^ (e - c) ∣ n - i + 1 + u := by
    have heq : n - i + 1 + u = n - t := by omega
    rw [heq]
    exact hdvd_nt
  exact ⟨r, s, u, e, hrsu, hc_lt_e, hm_le_ec, hdvd_j, hdvd_nj, hdvd_ni, by omega, by rw [hrs_eq]⟩

/-! ## Lemma `L2.2`: Master Triangle-Binomial Divisibility -/

private lemma factorization_choose_ge_of_mem_desc {p a k d : ℕ}
    (hp : p.Prime) (hkp : k < p) (hka : k ≤ a) (hdk : d < k) :
    (a - d).factorization p ≤ (Nat.choose a k).factorization p := by
  have ha_pos : ∀ t ∈ Finset.range k, a - t ≠ 0 := by
    intro t ht
    have := Finset.mem_range.mp ht
    omega
  have hdesc_eq : a.descFactorial k = k.factorial * Nat.choose a k :=
    Nat.descFactorial_eq_factorial_mul_choose a k
  have hk_fac0 : k.factorial.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [prime_dvd_factorial_iff hp]; omega
  have hchoose_fac : (Nat.choose a k).factorization p =
      ∑ t ∈ Finset.range k, (a - t).factorization p := by
    have h1 := congrArg (fun f => f p) (by
      rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.choose_pos hka).ne'] :
        (a.descFactorial k).factorization = k.factorial.factorization + (Nat.choose a k).factorization)
    simp only [Finsupp.add_apply, hk_fac0, zero_add] at h1
    rw [← h1, descFactorial_eq_prod_range, factorization_finset_prod p ha_pos]
  rw [hchoose_fac]
  exact Finset.single_le_sum (f := fun t => (a - t).factorization p) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hdk)

/-- **Lemma `L2.2` (Master Triangle-Binomial Divisibility):**
For all `2 ≤ i < j ≤ n / 2`, all `0 ≤ L1, L2, L3 < i` with `E = L1 + L2 + L3 - (i - 1)`,
and any threshold `B ≥ i` (covering BOTH `D_{≥ i}` at `B = i` and `D_{> i}` at `B = i + 1`):
```
(roughQuot B n i j) ^ E ∣
  (∏ m ∈ Icc 1 L1, j.choose m) *
  (∏ m ∈ Icc 1 L2, (n - j).choose m) *
  (∏ m ∈ Icc 1 L3, (n - i + m).choose m)
```
-/
theorem L2_2_master_triangle_divisibility {B n i j L1 L2 L3 : ℕ}
    (hi : 2 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hB : i ≤ B) (hL1 : L1 < i) (hL2 : L2 < i) (hL3 : L3 < i) :
    (roughQuot B n i j) ^ (L1 + L2 + L3 - (i - 1)) ∣
      (∏ m ∈ Finset.Icc 1 L1, Nat.choose j m) *
      (∏ m ∈ Finset.Icc 1 L2, Nat.choose (n - j) m) *
      (∏ m ∈ Finset.Icc 1 L3, Nat.choose (n - i + m) m) := by
  have hin : i ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  set E := L1 + L2 + L3 - (i - 1)
  set P1 := ∏ m ∈ Finset.Icc 1 L1, Nat.choose j m
  set P2 := ∏ m ∈ Finset.Icc 1 L2, Nat.choose (n - j) m
  set P3 := ∏ m ∈ Finset.Icc 1 L3, Nat.choose (n - i + m) m
  have hP1_ne : P1 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have hP2_ne : P2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have hP3_ne : P3 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have hLHS_ne : (roughQuot B n i j) ^ E ≠ 0 := pow_ne_zero E (roughQuot_pos hin).ne'
  have hRHS_ne : P1 * P2 * P3 ≠ 0 := mul_ne_zero (mul_ne_zero hP1_ne hP2_ne) hP3_ne
  rw [← Nat.factorization_le_iff_dvd hLHS_ne hRHS_ne]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (mul_ne_zero hP1_ne hP2_ne) hP3_ne,
      Nat.factorization_mul hP1_ne hP2_ne]
  simp only [Finsupp.add_apply]
  rw [factorization_roughQuot hin hjn_le]
  split_ifs with hBp
  · by_cases hp : p.Prime
    · set m := (Nat.choose n i).factorization p - (Nat.choose n j).factorization p
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hip : i ≤ p := le_trans hB hBp
        obtain ⟨r, s, u, e, hrsu, _, hm_le_ec, hdvd_j, hdvd_nj, hdvd_ni, _, _⟩ :=
          L2_1_barycentric_cell hi hij hjn hp hip hm_pos
        have hm_j : m ≤ (j - r).factorization p := by
          have hdvd_m : p ^ m ∣ j - r := dvd_trans (Nat.pow_dvd_pow p hm_le_ec) hdvd_j
          have hne : j - r ≠ 0 := by omega
          exact (hp.pow_dvd_iff_le_factorization hne).mp hdvd_m
        have hm_nj : m ≤ (n - j - s).factorization p := by
          have hdvd_m : p ^ m ∣ n - j - s := dvd_trans (Nat.pow_dvd_pow p hm_le_ec) hdvd_nj
          have hne : n - j - s ≠ 0 := by omega
          exact (hp.pow_dvd_iff_le_factorization hne).mp hdvd_m
        have hm_ni : m ≤ (n - i + 1 + u).factorization p := by
          have hdvd_m : p ^ m ∣ n - i + 1 + u := dvd_trans (Nat.pow_dvd_pow p hm_le_ec) hdvd_ni
          have hne : n - i + 1 + u ≠ 0 := by omega
          exact (hp.pow_dvd_iff_le_factorization hne).mp hdvd_m
        have hP1_ge : (L1 - r) * m ≤ P1.factorization p := by
          rw [factorization_finset_prod p (fun k hk => (Nat.choose_pos (by rw [Finset.mem_Icc] at hk; omega)).ne')]
          calc (L1 - r) * m
              = ∑ _k ∈ Finset.Icc (r + 1) L1, m := by simp [Nat.card_Icc]
            _ ≤ ∑ k ∈ Finset.Icc (r + 1) L1, (Nat.choose j k).factorization p := by
                apply Finset.sum_le_sum
                intro k hk
                rw [Finset.mem_Icc] at hk
                exact le_trans hm_j (factorization_choose_ge_of_mem_desc hp (by omega) (by omega) (by omega))
            _ ≤ ∑ k ∈ Finset.Icc 1 L1, (Nat.choose j k).factorization p := by
                apply Finset.sum_le_sum_of_subset
                intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        have hP2_ge : (L2 - s) * m ≤ P2.factorization p := by
          rw [factorization_finset_prod p (fun k hk => (Nat.choose_pos (by rw [Finset.mem_Icc] at hk; omega)).ne')]
          calc (L2 - s) * m
              = ∑ _k ∈ Finset.Icc (s + 1) L2, m := by simp [Nat.card_Icc]
            _ ≤ ∑ k ∈ Finset.Icc (s + 1) L2, (Nat.choose (n - j) k).factorization p := by
                apply Finset.sum_le_sum
                intro k hk
                rw [Finset.mem_Icc] at hk
                exact le_trans hm_nj (factorization_choose_ge_of_mem_desc hp (by omega) (by omega) (by omega))
            _ ≤ ∑ k ∈ Finset.Icc 1 L2, (Nat.choose (n - j) k).factorization p := by
                apply Finset.sum_le_sum_of_subset
                intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        have hP3_ge : (L3 - u) * m ≤ P3.factorization p := by
          rw [factorization_finset_prod p (fun k hk => (Nat.choose_pos (by rw [Finset.mem_Icc] at hk; omega)).ne')]
          calc (L3 - u) * m
              = ∑ _k ∈ Finset.Icc (u + 1) L3, m := by simp [Nat.card_Icc]
            _ ≤ ∑ k ∈ Finset.Icc (u + 1) L3, (Nat.choose (n - i + k) k).factorization p := by
                apply Finset.sum_le_sum
                intro k hk
                rw [Finset.mem_Icc] at hk
                have hd : n - i + k - (k - 1 - u) = n - i + 1 + u := by omega
                have hstep := factorization_choose_ge_of_mem_desc (a := n - i + k) (k := k) (d := k - 1 - u)
                  hp (by omega) (by omega) (by omega)
                rw [hd] at hstep
                exact le_trans hm_ni hstep
            _ ≤ ∑ k ∈ Finset.Icc 1 L3, (Nat.choose (n - i + k) k).factorization p := by
                apply Finset.sum_le_sum_of_subset
                intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        have hE_le : E ≤ (L1 - r) + (L2 - s) + (L3 - u) := by omega
        calc E * m
            ≤ ((L1 - r) + (L2 - s) + (L3 - u)) * m := Nat.mul_le_mul_right m hE_le
          _ = (L1 - r) * m + (L2 - s) * m + (L3 - u) * m := by ring
          _ ≤ P1.factorization p + P2.factorization p + P3.factorization p := by omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_sub, mul_zero]
      exact Nat.zero_le _
  · simp

/-! ## Section: T2_ThreeWayLegendre.lean -/

/-!
# T2: Joint Mod-`p^M` 3-Way Legendre Cancellation (`L3.1`–`L3.3`)

Formalizes the Joint Mod-`p^M` Three-Way Legendre Cancellation engine (strict `i ≥ 3`, sharp `max(La, Lb) < p ≤ i` Level-1 annihilation, `Option ℤ` empty-max convention):
- **Fix #1:** Sharp algebraic Level-1 Annihilation for `max La Lb < p ≤ i` (covering both `max(La, Lb) < p < i` and strict `p = i`).
- **Fix #2:** Strict `<` in `L3.1` for all `i ≥ 3` (where `2*La + Lb ≥ i ≥ 3` forces `La ≥ 2 ∨ Lb ≥ 1`).
- **Fix #3:** `Q_p = i` empty-max convention (`C_const : Option ℤ = none`) and `sPlus` safe slope.
- Plus exact `O(1)` closed forms for `f_{La,q}`, `g_{Lb,q}`, and the sound lower bound `minFFLb`
  (eliminating `y`-looping for all primes except `i = 29, p = 2`), plus the monotone `phiP` bound and `K_lin` linearization.
-/

def Sa (La : ℕ) : ℕ := La * (La + 1) / 2
def Sb (Lb : ℕ) : ℕ := Lb * (Lb + 1) / 2
def Pn (La Lb : ℕ) : ℕ := 2 * Sa La + Sb Lb

/-- The Master Triangle-Binomial RHS product `R(n, i, j, La, Lb)`. -/
def triR (n i j La Lb : ℕ) : ℕ :=
  (∏ m ∈ Finset.Icc 1 La, Nat.choose j m) *
  (∏ m ∈ Finset.Icc 1 La, Nat.choose (n - j) m) *
  (∏ m ∈ Finset.Icc 1 Lb, Nat.choose (n - i + m) m)

/-- Net signed `p`-adic exponent `Ψ_p(n, j) = E * v_p(C(n, i)) - v_p(triR)`. -/
def psiP (p n i j La Lb E : ℕ) : ℤ :=
  (E : ℤ) * ((Nat.choose n i).factorization p : ℤ) - ((triR n i j La Lb).factorization p : ℤ)

/-- Subtraction-safe modular difference `(a - b) mod q` in `ℕ`. -/
def modSub (a b q : ℕ) : ℕ := (a % q + q - b % q) % q

lemma modSub_eq_sub_mod {a b q : ℕ} (hq : 0 < q) (hba : b ≤ a) :
    (a - b) % q = modSub a b q := by
  unfold modSub
  set r1 := b % q
  set r2 := (a - b) % q
  have h1 : a = b + (a - b) := (Nat.add_sub_cancel' hba).symm
  have haq : a % q = (r1 + r2) % q := by
    conv_lhs => rw [h1]
    exact Nat.add_mod b (a - b) q
  have hb_lt : r1 < q := Nat.mod_lt b hq
  have hd_lt : r2 < q := Nat.mod_lt (a - b) hq
  rw [haq]
  by_cases hsum : q ≤ r1 + r2
  · have hmod1 : (r1 + r2) % q = r1 + r2 - q := by
      have h2 : r1 + r2 = q + (r1 + r2 - q) := by omega
      conv_lhs => rw [h2, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    have h3 : r1 + r2 - q + q - r1 = r2 := by omega
    rw [h3, Nat.mod_eq_of_lt hd_lt]
  · rw [Nat.mod_eq_of_lt (by omega : r1 + r2 < q)]
    have h3 : r1 + r2 + q - r1 = q + r2 := by omega
    rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]

lemma modSub_mod_left (a b q : ℕ) : modSub (a % q) b q = modSub a b q := by
  simp [modSub]

lemma modSub_mod_right (a b q : ℕ) : modSub a (b % q) q = modSub a b q := by
  simp [modSub]

lemma modSub_of_dvd {a b q Q : ℕ} (hdvd : q ∣ Q) :
    modSub (a % Q) (b % Q) q = modSub a b q := by
  simp [modSub, Nat.mod_mod_of_dvd _ hdvd]

lemma modSub_lt {a b q : ℕ} (hq : 0 < q) : modSub a b q < q :=
  Nat.mod_lt _ hq

lemma add_modSub_cases {x y q : ℕ} (hx : x < q) (hy : y < q) :
    (y ≤ x ∧ y + modSub x y q = x) ∨ (x < y ∧ y + modSub x y q = x + q) := by
  unfold modSub
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : y ≤ x
  · left
    refine ⟨h, ?_⟩
    have h1 : x + q - y = q + (x - y) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Indicator count `f_{La, q}(u) = #{m ∈ [1, La] : u < m % q}`. -/
def fInd (La q u : ℕ) : ℕ :=
  ((Finset.Icc 1 La).filter (fun m => u < m % q)).card

/-- Indicator count `g_{Lb, q}(w) = #{m ∈ [1, Lb] : (w + m) % q < m % q}`. -/
def gInd (Lb q w : ℕ) : ℕ :=
  ((Finset.Icc 1 Lb).filter (fun m => (w + m) % q < m % q)).card

/-- Exact closed form for `fInd`: `(La / q) * (q - 1 - u) + (La % q - u)`. -/
def fClosed (La q u : ℕ) : ℕ :=
  (La / q) * (q - 1 - u) + (La % q - u)

/-- Exact closed form for `gInd`: `(Lb / q) * w + ((Lb % q + w + 1) - q)`. -/
def gClosed (Lb q w : ℕ) : ℕ :=
  (Lb / q) * w + ((Lb % q + w + 1) - q)

/-- Per-level Legendre difference `Δ_q(x, y)`. -/
def deltaQ (i La Lb E q x y : ℕ) : ℤ :=
  (if x % q < i % q then (E : ℤ) else 0) -
  (fInd La q (y % q) : ℤ) -
  (fInd La q (modSub x y q) : ℤ) -
  (gInd Lb q (modSub x i q) : ℤ)

/-! ## Part 1: Lemma `L3.1` (3-Way Coupled Smooth-Part Inequality, `i ≥ 3` Strict) -/

lemma sum_Icc_eq_Sa (L : ℕ) : ∑ m ∈ Finset.Icc 1 L, m = Sa L := by
  unfold Sa
  have h2 : 2 * ∑ m ∈ Finset.Icc 1 L, m = L * (L + 1) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.mul_add, ih]
      ring
  exact Nat.eq_div_of_mul_eq_right (by decide) (by linarith)

lemma triR_pos {n i j La Lb : ℕ} (hij : i < j) (hjn : j ≤ n / 2)
    (hLa : La < i) (_hLb : Lb < i) : 0 < triR n i j La Lb := by
  unfold triR
  have h1 : 0 < ∏ m ∈ Finset.Icc 1 La, Nat.choose j m :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm =>
      (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne')
  have h2 : 0 < ∏ m ∈ Finset.Icc 1 La, Nat.choose (n - j) m :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm =>
      (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne')
  have h3 : 0 < ∏ m ∈ Finset.Icc 1 Lb, Nat.choose (n - i + m) m :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm =>
      (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne')
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

private lemma amgm_choose_pair_le {n j m : ℕ} (hjn : j ≤ n) :
    Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2 ≤ n ^ (2 * m) := by
  have hfac : Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2 =
      ∏ a ∈ Finset.range m, (4 * (j - a) * (n - j - a)) := by
    have h1 : j.descFactorial m = m.factorial * Nat.choose j m :=
      Nat.descFactorial_eq_factorial_mul_choose j m
    have h2 : (n - j).descFactorial m = m.factorial * Nat.choose (n - j) m :=
      Nat.descFactorial_eq_factorial_mul_choose (n - j) m
    have hprod : ∏ a ∈ Finset.range m, (4 * (j - a) * (n - j - a)) =
        4 ^ m * (j.descFactorial m * (n - j).descFactorial m) := by
      rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range,
          show (4 : ℕ) ^ m = ∏ _a ∈ Finset.range m, (4 : ℕ) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _; ring
    rw [hprod, h1, h2]
    ring
  rw [hfac]
  calc ∏ a ∈ Finset.range m, (4 * (j - a) * (n - j - a))
      ≤ ∏ _a ∈ Finset.range m, n ^ 2 := by
        apply Finset.prod_le_prod
        intro a _
        have hsum : (j - a) + (n - j - a) ≤ n := by omega
        have ham : 4 * (j - a) * (n - j - a) ≤ ((j - a) + (n - j - a)) ^ 2 := by
          zify; nlinarith [sq_nonneg (((j - a : ℕ) : ℤ) - ((n - j - a : ℕ) : ℤ))]
        exact le_trans ham (Nat.pow_le_pow_left hsum 2)
    _ = n ^ (2 * m) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

private lemma amgm_choose_pair_lt {n j m : ℕ} (hjn : j ≤ n) (hm2 : 2 ≤ m) (hjm : m ≤ j)
    (_hnjm : m ≤ n - j) :
    Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2 < n ^ (2 * m) := by
  have hfac : Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2 =
      ∏ a ∈ Finset.range m, (4 * (j - a) * (n - j - a)) := by
    have h1 : j.descFactorial m = m.factorial * Nat.choose j m :=
      Nat.descFactorial_eq_factorial_mul_choose j m
    have h2 : (n - j).descFactorial m = m.factorial * Nat.choose (n - j) m :=
      Nat.descFactorial_eq_factorial_mul_choose (n - j) m
    have hprod : ∏ a ∈ Finset.range m, (4 * (j - a) * (n - j - a)) =
        4 ^ m * (j.descFactorial m * (n - j).descFactorial m) := by
      rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range,
          show (4 : ℕ) ^ m = ∏ _a ∈ Finset.range m, (4 : ℕ) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _; ring
    rw [hprod, h1, h2]
    ring
  rw [hfac, show n ^ (2 * m) = ∏ _a ∈ Finset.range m, n ^ 2 by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]]
  have h1mem : (1 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h1mem]
  have hlt1 : 4 * (j - 1) * (n - j - 1) < n ^ 2 := by
    have hsum : (j - 1) + (n - j - 1) < n := by omega
    have ham : 4 * (j - 1) * (n - j - 1) ≤ ((j - 1) + (n - j - 1)) ^ 2 := by
      zify; nlinarith [sq_nonneg (((j - 1 : ℕ) : ℤ) - ((n - j - 1 : ℕ) : ℤ))]
    exact lt_of_le_of_lt ham (Nat.pow_lt_pow_left hsum (by decide))
  have hrest_le : ∏ a ∈ (Finset.range m).erase 1, (4 * (j - a) * (n - j - a)) ≤
      ∏ _a ∈ (Finset.range m).erase 1, n ^ 2 := by
    apply Finset.prod_le_prod
    intro a _
    have hsum : (j - a) + (n - j - a) ≤ n := by omega
    have ham : 4 * (j - a) * (n - j - a) ≤ ((j - a) + (n - j - a)) ^ 2 := by
      zify; nlinarith [sq_nonneg (((j - a : ℕ) : ℤ) - ((n - j - a : ℕ) : ℤ))]
    exact le_trans ham (Nat.pow_le_pow_left hsum 2)
  have hrest_pos : 0 < ∏ _a ∈ (Finset.range m).erase 1, n ^ 2 :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero 2 (by omega))
  calc 4 * (j - 1) * (n - j - 1) * ∏ a ∈ (Finset.range m).erase 1, (4 * (j - a) * (n - j - a))
      ≤ 4 * (j - 1) * (n - j - 1) * ∏ _a ∈ (Finset.range m).erase 1, n ^ 2 :=
        Nat.mul_le_mul_left _ hrest_le
    _ < n ^ 2 * ∏ _a ∈ (Finset.range m).erase 1, n ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos

private lemma upper_choose_lt {n i m : ℕ} (hm1 : 1 ≤ m) (hmi : m < i) (hin : i ≤ n) :
    Nat.choose (n - i + m) m * m.factorial < n ^ m := by
  have hfac : Nat.choose (n - i + m) m * m.factorial =
      ∏ a ∈ Finset.range m, (n - i + m - a) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]
  rw [hfac, show n ^ m = ∏ _a ∈ Finset.range m, n by rw [Finset.prod_const, Finset.card_range]]
  have h0mem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ h0mem, ← Finset.mul_prod_erase _ _ h0mem]
  have hlt0 : n - i + m - 0 < n := by omega
  have hrest_le : ∏ a ∈ (Finset.range m).erase 0, (n - i + m - a) ≤
      ∏ _a ∈ (Finset.range m).erase 0, n :=
    Finset.prod_le_prod fun a _ => by omega
  have hrest_pos : 0 < ∏ _a ∈ (Finset.range m).erase 0, n :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by omega)
  calc (n - i + m - 0) * ∏ a ∈ (Finset.range m).erase 0, (n - i + m - a)
      ≤ (n - i + m - 0) * ∏ _a ∈ (Finset.range m).erase 0, n := Nat.mul_le_mul_left _ hrest_le
    _ < n * ∏ _a ∈ (Finset.range m).erase 0, n := Nat.mul_lt_mul_of_pos_right hlt0 hrest_pos

/-- Strict upper bound on `triR` for all `i ≥ 3` and `2*La + Lb ≥ i` (Fix #2). -/
lemma triR_strict_upper_bound {n i j La Lb : ℕ}
    (hi3 : 3 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hLa : La < i) (hLb : Lb < i) (hE : 0 < 2 * La + Lb - (i - 1)) :
    triR n i j La Lb * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb < n ^ Pn La Lb := by
  have hin : i ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have hA_eq :
      (∏ m ∈ Finset.Icc 1 La, Nat.choose j m) * (∏ m ∈ Finset.Icc 1 La, Nat.choose (n - j) m) *
        4 ^ Sa La * (superfactorial La) ^ 2 =
      ∏ m ∈ Finset.Icc 1 La, (Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2) := by
    unfold superfactorial
    rw [← sum_Icc_eq_Sa La, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    simp only [Finset.prod_mul_distrib]
  have hB_eq :
      (∏ m ∈ Finset.Icc 1 Lb, Nat.choose (n - i + m) m) * superfactorial Lb =
      ∏ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m * m.factorial) := by
    unfold superfactorial
    rw [Finset.prod_mul_distrib]
  have hA_pow : ∏ m ∈ Finset.Icc 1 La, n ^ (2 * m) = n ^ (2 * Sa La) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_Icc_eq_Sa]
  have hB_pow : ∏ m ∈ Finset.Icc 1 Lb, n ^ m = n ^ Sb Lb := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Icc_eq_Sa]; rfl
  have hA_le : ∏ m ∈ Finset.Icc 1 La, (Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2) ≤
      n ^ (2 * Sa La) := by
    rw [← hA_pow]
    exact Finset.prod_le_prod fun m _ => amgm_choose_pair_le hjn_le
  have hB_le : ∏ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m * m.factorial) ≤ n ^ Sb Lb := by
    rw [← hB_pow]
    exact Finset.prod_le_prod fun m hm => by
      rw [Finset.mem_Icc] at hm
      exact le_of_lt (upper_choose_lt hm.1 (by omega) hin)
  have hA_pos : 0 < n ^ (2 * Sa La) := pow_pos (by omega) _
  have hB_pos : 0 < n ^ Sb Lb := pow_pos (by omega) _
  have hLHS_eq : triR n i j La Lb * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb =
      (∏ m ∈ Finset.Icc 1 La, (Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2)) *
      (∏ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m * m.factorial)) := by
    unfold triR
    rw [← hA_eq, ← hB_eq]
    ring
  rw [hLHS_eq, Pn, pow_add]
  have hdisj : 2 ≤ La ∨ 1 ≤ Lb := by omega
  rcases hdisj with hLa2 | hLb1
  · have hA_lt : ∏ m ∈ Finset.Icc 1 La, (Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2) <
        n ^ (2 * Sa La) := by
      rw [← hA_pow]
      have hmem : La ∈ Finset.Icc 1 La := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      have hlt_top := amgm_choose_pair_lt hjn_le hLa2 (by omega) (by omega)
      have hrest := Finset.prod_le_prod (s := (Finset.Icc 1 La).erase La)
        (f := fun m => Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2)
        (g := fun m => n ^ (2 * m)) (fun m _ => amgm_choose_pair_le hjn_le)
      have hrpos : 0 < ∏ m ∈ (Finset.Icc 1 La).erase La, n ^ (2 * m) :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by omega))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest) (Nat.mul_lt_mul_of_pos_right hlt_top hrpos)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hB_le) (Nat.mul_lt_mul_of_pos_right hA_lt hB_pos)
  · have hB_lt : ∏ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m * m.factorial) < n ^ Sb Lb := by
      rw [← hB_pow]
      have hmem : Lb ∈ Finset.Icc 1 Lb := Finset.mem_Icc.mpr ⟨hLb1, le_rfl⟩
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      have hlt_top := upper_choose_lt hLb1 hLb hin
      have hrest := Finset.prod_le_prod (s := (Finset.Icc 1 Lb).erase Lb)
        (f := fun m => Nat.choose (n - i + m) m * m.factorial)
        (g := fun m => n ^ m) (fun m hm => by
          have hm' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)
          exact le_of_lt (upper_choose_lt hm'.1 (by omega) hin))
      have hrpos : 0 < ∏ m ∈ (Finset.Icc 1 Lb).erase Lb, n ^ m :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by omega))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest) (Nat.mul_lt_mul_of_pos_right hlt_top hrpos)
    have hA_lhs_pos : 0 < ∏ m ∈ Finset.Icc 1 La, (Nat.choose j m * Nat.choose (n - j) m * 4 ^ m * m.factorial ^ 2) :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm => by
        rw [Finset.mem_Icc] at hm
        have hc1 := (Nat.choose_pos (by omega : m ≤ j)).ne'
        have hc2 := (Nat.choose_pos (by omega : m ≤ n - j)).ne'
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) (pow_ne_zero _ (by decide)))
          (pow_ne_zero _ (Nat.factorial_ne_zero m)))
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hB_lt hA_lhs_pos) (Nat.mul_le_mul_right _ hA_le)

/-- **Lemma `L3.1` (Exact Pure-`ℕ` 3-Way Coupled Smooth-Part Inequality, `i ≥ 3`):** -/
theorem L3_1_three_way_coupled_nat {B n i j La Lb : ℕ}
    (h : IsCounterexampleAt B n i j) (hi3 : 3 ≤ i) (hB : i ≤ B)
    (hLa : La < i) (hLb : Lb < i) (hE : 0 < 2 * La + Lb - (i - 1)) :
    let E := 2 * La + Lb - (i - 1)
    (Nat.choose n i) ^ E * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb *
      smoothPart B (triR n i j La Lb) <
      n ^ Pn La Lb * (smoothPart B (Nat.choose n i)) ^ E := by
  intro E
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hce : IsCounterexampleAt B n i j := ⟨hi1, hij, hjn, hno⟩
  have hin : i ≤ n := by omega
  have hni_ne : Nat.choose n i ≠ 0 := (Nat.choose_pos hin).ne'
  have hR_pos : 0 < triR n i j La Lb := triR_pos hij hjn hLa hLb
  have hR_ne : triR n i j La Lb ≠ 0 := hR_pos.ne'
  -- Step 1: (roughPart B (C(n, i)))^E ∣ roughPart B (triR)
  have hdvd_R : (roughPart B (Nat.choose n i)) ^ E ∣ triR n i j La Lb := by
    rw [← roughQuot_eq_roughPart_of_counterexample hce, show E = La + La + Lb - (i - 1) by omega]
    exact L2_2_master_triangle_divisibility (by omega) hij hjn hB hLa hLa hLb
  have hdvd_roughR : (roughPart B (Nat.choose n i)) ^ E ∣ roughPart B (triR n i j La Lb) := by
    have hL_ne : (roughPart B (Nat.choose n i)) ^ E ≠ 0 :=
      pow_ne_zero E (roughPart_pos hni_ne).ne'
    have hRR_ne : roughPart B (triR n i j La Lb) ≠ 0 := (roughPart_pos hR_ne).ne'
    rw [← Nat.factorization_le_iff_dvd hL_ne hRR_ne]
    have hle_R := (Nat.factorization_le_iff_dvd hL_ne hR_ne).mpr hdvd_R
    intro p
    have hp_le := hle_R p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_roughPart] at hp_le ⊢
    rw [factorization_roughPart]
    split_ifs with hBp
    · simp only [hBp, ↓reduceIte] at hp_le; exact hp_le
    · simp
  have hrough_le : (roughPart B (Nat.choose n i)) ^ E ≤ roughPart B (triR n i j La Lb) :=
    Nat.le_of_dvd (roughPart_pos hR_ne) hdvd_roughR
  -- Step 2: Multiply by (smoothPart B (C(n, i)))^E * smoothPart B (triR)
  have hmul_le : (Nat.choose n i) ^ E * smoothPart B (triR n i j La Lb) ≤
      triR n i j La Lb * (smoothPart B (Nat.choose n i)) ^ E := by
    have h1 := smoothPart_mul_roughPart (B := B) hni_ne
    have h2 := smoothPart_mul_roughPart (B := B) hR_ne
    calc (Nat.choose n i) ^ E * smoothPart B (triR n i j La Lb)
        = (smoothPart B (Nat.choose n i) * roughPart B (Nat.choose n i)) ^ E *
            smoothPart B (triR n i j La Lb) := by rw [h1]
      _ = (roughPart B (Nat.choose n i)) ^ E *
            (smoothPart B (triR n i j La Lb) * (smoothPart B (Nat.choose n i)) ^ E) := by
            rw [mul_pow]; ring
      _ ≤ roughPart B (triR n i j La Lb) *
            (smoothPart B (triR n i j La Lb) * (smoothPart B (Nat.choose n i)) ^ E) :=
            Nat.mul_le_mul_right _ hrough_le
      _ = (smoothPart B (triR n i j La Lb) * roughPart B (triR n i j La Lb)) *
            (smoothPart B (Nat.choose n i)) ^ E := by ring
      _ = triR n i j La Lb * (smoothPart B (Nat.choose n i)) ^ E := by rw [h2]
  -- Step 3: Combine with triR_strict_upper_bound
  have hstrict := triR_strict_upper_bound hi3 hij hjn hLa hLb hE
  have hsm_pos : 0 < (smoothPart B (Nat.choose n i)) ^ E :=
    pow_pos (smoothPart_pos hni_ne) E
  calc (Nat.choose n i) ^ E * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb *
        smoothPart B (triR n i j La Lb)
      = ((Nat.choose n i) ^ E * smoothPart B (triR n i j La Lb)) *
          (4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb) := by ring
    _ ≤ (triR n i j La Lb * (smoothPart B (Nat.choose n i)) ^ E) *
          (4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb) :=
        Nat.mul_le_mul_right _ hmul_le
    _ = (triR n i j La Lb * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb) *
          (smoothPart B (Nat.choose n i)) ^ E := by ring
    _ < n ^ Pn La Lb * (smoothPart B (Nat.choose n i)) ^ E :=
        Nat.mul_lt_mul_of_pos_right hstrict hsm_pos

/-- Logarithm of `smoothPart B m` expanded over `(Finset.range B).filter Nat.Prime`. -/
lemma log_smoothPart_eq_sum {B m : ℕ} (hm : m ≠ 0) :
    Real.log (smoothPart B m : ℝ) =
      ∑ p ∈ (Finset.range B).filter Nat.Prime, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  unfold smoothPart
  have hsub : m.primeFactors.filter (· < B) ⊆ (Finset.range B).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hp.1.1⟩
  have hprod_eq : ∏ p ∈ m.primeFactors.filter (· < B), p ^ m.factorization p =
      ∏ p ∈ (Finset.range B).filter Nat.Prime, p ^ m.factorization p := by
    apply Finset.prod_subset hsub
    intro p hp hnot
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have h0 : m.factorization p = 0 := by
      by_contra hne
      have hdvd : p ∣ m := hp.2.dvd_iff_one_le_factorization hm |>.mpr (Nat.pos_of_ne_zero hne)
      exact hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hm⟩, hp.1⟩)
    simp [h0]
  rw [hprod_eq, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact_mod_cast pow_ne_zero (m.factorization p) hp.2.ne_zero

/-- **Lemma `L3.1` (Real-Logarithm Form, `i ≥ 3`):** -/
theorem L3_1_three_way_coupled_log {B n i j La Lb : ℕ}
    (h : IsCounterexampleAt B n i j) (hi3 : 3 ≤ i) (hB : i ≤ B)
    (hLa : La < i) (hLb : Lb < i) (hE : 0 < 2 * La + Lb - (i - 1)) :
    let E := 2 * La + Lb - (i - 1)
    (E : ℝ) * Real.log (Nat.choose n i : ℝ) + (Sa La : ℝ) * Real.log 4 +
      2 * Real.log (superfactorial La : ℝ) + Real.log (superfactorial Lb : ℝ) <
      (Pn La Lb : ℝ) * Real.log (n : ℝ) +
      ∑ p ∈ (Finset.range B).filter Nat.Prime, (psiP p n i j La Lb E : ℝ) * Real.log (p : ℝ) := by
  intro E
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hce : IsCounterexampleAt B n i j := ⟨hi1, hij, hjn, hno⟩
  have hin : i ≤ n := by omega
  have hni_pos : 0 < Nat.choose n i := Nat.choose_pos hin
  have hR_pos : 0 < triR n i j La Lb := triR_pos hij hjn hLa hLb
  have hnat := L3_1_three_way_coupled_nat hce hi3 hB hLa hLb hE
  have hreal : (((Nat.choose n i) ^ E * 4 ^ Sa La * (superfactorial La) ^ 2 * superfactorial Lb *
      smoothPart B (triR n i j La Lb) : ℕ) : ℝ) <
      ((n ^ Pn La Lb * (smoothPart B (Nat.choose n i)) ^ E : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hLpos : (0 : ℝ) < (((Nat.choose n i) ^ E * 4 ^ Sa La * (superfactorial La) ^ 2 *
      superfactorial Lb * smoothPart B (triR n i j La Lb) : ℕ) : ℝ) := by
    have h1 : 0 < superfactorial La := superfactorial_pos La
    have h2 : 0 < superfactorial Lb := superfactorial_pos Lb
    have h3 : 0 < smoothPart B (triR n i j La Lb) := smoothPart_pos hR_pos.ne'
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos hni_pos E) (pow_pos (by decide : 0 < 4) (Sa La))) (pow_pos h1 2)) h2) h3
  have hlog := Real.log_lt_log hLpos hreal
  have hcni_ne : (Nat.choose n i : ℝ) ≠ 0 := by exact_mod_cast hni_pos.ne'
  have hGLa_ne : (superfactorial La : ℝ) ≠ 0 := by exact_mod_cast (superfactorial_pos La).ne'
  have hGLb_ne : (superfactorial Lb : ℝ) ≠ 0 := by exact_mod_cast (superfactorial_pos Lb).ne'
  have hsmR_ne : (smoothPart B (triR n i j La Lb) : ℝ) ≠ 0 := by
    exact_mod_cast (smoothPart_pos hR_pos.ne').ne'
  have hsmC_ne : (smoothPart B (Nat.choose n i) : ℝ) ≠ 0 := by
    exact_mod_cast (smoothPart_pos hni_pos.ne').ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hL_log : Real.log (((Nat.choose n i) ^ E * 4 ^ Sa La * (superfactorial La) ^ 2 *
      superfactorial Lb * smoothPart B (triR n i j La Lb) : ℕ) : ℝ) =
      (E : ℝ) * Real.log (Nat.choose n i : ℝ) + (Sa La : ℝ) * Real.log 4 +
      2 * Real.log (superfactorial La : ℝ) + Real.log (superfactorial Lb : ℝ) +
      Real.log (smoothPart B (triR n i j La Lb) : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) hsmR_ne,
        Real.log_mul (by positivity) hGLb_ne,
        Real.log_mul (by positivity) (pow_ne_zero 2 hGLa_ne),
        Real.log_mul (pow_ne_zero E hcni_ne) (pow_ne_zero _ (by norm_num)),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hR_log : Real.log ((n ^ Pn La Lb * (smoothPart B (Nat.choose n i)) ^ E : ℕ) : ℝ) =
      (Pn La Lb : ℝ) * Real.log (n : ℝ) + (E : ℝ) * Real.log (smoothPart B (Nat.choose n i) : ℝ) := by
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hn_ne) (pow_ne_zero _ hsmC_ne), Real.log_pow, Real.log_pow]
  rw [hL_log, hR_log, log_smoothPart_eq_sum hR_pos.ne', log_smoothPart_eq_sum hni_pos.ne'] at hlog
  have hpsi_sum :
      (E : ℝ) * (∑ p ∈ (Finset.range B).filter Nat.Prime, ((Nat.choose n i).factorization p : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.range B).filter Nat.Prime, ((triR n i j La Lb).factorization p : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.range B).filter Nat.Prime, (psiP p n i j La Lb E : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold psiP
    push_cast
    ring
  linarith

/-! ## Part 2: Exact Closed Forms for `fInd`, `gInd`, `minFFLb`, and Lemma `L3.2` -/

lemma fInd_eq_closed (La q u : ℕ) (hq : 0 < q) (hu : u < q) :
    fInd La q u = fClosed La q u := by
  unfold fInd fClosed
  induction La with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
    rw [hIcc, Finset.filter_insert]
    have hdiv : L = q * (L / q) + L % q := (Nat.div_add_mod L q).symm
    have hLmod_lt : L % q < q := Nat.mod_lt L hq
    by_cases hwrap : L % q + 1 = q
    · have h1 : L + 1 = q * (L / q + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hmod_succ : (L + 1) % q = 0 := by rw [h1, Nat.mul_mod_right]
      have hdiv_succ : (L + 1) / q = L / q + 1 := by rw [h1, Nat.mul_div_right _ hq]
      rw [hmod_succ, hdiv_succ]
      simp only [Nat.not_lt_zero, ↓reduceIte, ih]
      have hsub1 : L % q - u = q - 1 - u := by omega
      rw [hsub1]
      have hmul : (L / q + 1) * (q - 1 - u) = (L / q) * (q - 1 - u) + (q - 1 - u) := by ring
      omega
    · have h1 : L + 1 = q * (L / q) + (L % q + 1) := by omega
      have hmod_succ : (L + 1) % q = L % q + 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv_succ : (L + 1) / q = L / q := by
        rw [h1, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : L % q + 1 < q), add_zero]
      rw [hmod_succ, hdiv_succ]
      split_ifs with hlt
      · rw [Finset.card_insert_of_notMem (by simp [hnot]), ih]; omega
      · rw [ih]; omega

lemma gInd_eq_closed (Lb q w : ℕ) (hq : 0 < q) (hw : w < q) :
    gInd Lb q w = gClosed Lb q w := by
  unfold gInd gClosed
  induction Lb with
  | zero => simp; omega
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
    rw [hIcc, Finset.filter_insert]
    have hdiv : L = q * (L / q) + L % q := (Nat.div_add_mod L q).symm
    have hLmod_lt : L % q < q := Nat.mod_lt L hq
    have hcond : ∀ m : ℕ, ((w + m) % q < m % q) ↔ q ≤ w + m % q := by
      intro m
      have hm_lt : m % q < q := Nat.mod_lt m hq
      have heq : (w + m) % q = (w + m % q) % q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hw]
      rw [heq]
      by_cases hge : q ≤ w + m % q
      · have hmod : (w + m % q) % q = w + m % q - q := by
          have h1 : w + m % q = q + (w + m % q - q) := by omega
          conv_lhs => rw [h1, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]; exact ⟨fun _ => hge, fun _ => by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨fun h => by omega, fun h => absurd h hge⟩
    by_cases hwrap : L % q + 1 = q
    · have h1 : L + 1 = q * (L / q + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hmod_succ : (L + 1) % q = 0 := by rw [h1, Nat.mul_mod_right]
      have hdiv_succ : (L + 1) / q = L / q + 1 := by rw [h1, Nat.mul_div_right _ hq]
      rw [hmod_succ, hdiv_succ]
      simp only [Nat.not_lt_zero, ↓reduceIte, ih]
      have hsub1 : L % q + w + 1 - q = w := by omega
      have hsub2 : 0 + w + 1 - q = 0 := by omega
      rw [hsub1, hsub2]
      have hmul : (L / q + 1) * w = (L / q) * w + w := by ring
      omega
    · have h1 : L + 1 = q * (L / q) + (L % q + 1) := by omega
      have hmod_succ : (L + 1) % q = L % q + 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv_succ : (L + 1) / q = L / q := by
        rw [h1, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : L % q + 1 < q), add_zero]
      split_ifs with hlt
      · have hge : q ≤ w + (L + 1) % q := (hcond (L + 1)).mp hlt
        rw [Finset.card_insert_of_notMem (by simp [hnot]), ih, hmod_succ, hdiv_succ]
        rw [hmod_succ] at hge
        omega
      · have hlt' : w + (L + 1) % q < q := by
          have := (hcond (L + 1)).not.mp hlt; omega
        rw [ih, hmod_succ, hdiv_succ]
        rw [hmod_succ] at hlt'
        omega

/-- Sound `O(1)` closed-form lower bound on `min_y (fInd La q y + fInd La q (modSub x y q))`. -/
def minFFLb (La q x : ℕ) : ℕ :=
  let qa := La / q
  let ra := La % q
  if x = q - 1 then qa * (q - 1) + (2 * ra - (q - 1))
  else qa * (q - 2 - x) + (2 * ra - q - x)

lemma minFFLb_le {La q x y : ℕ} (hq : 0 < q) (hx : x < q) (hy : y < q) :
    minFFLb La q x ≤ fInd La q y + fInd La q (modSub x y q) := by
  have hz : modSub x y q < q := modSub_lt hq
  rw [fInd_eq_closed La q y hq hy, fInd_eq_closed La q (modSub x y q) hq hz]
  unfold fClosed minFFLb
  dsimp only
  set qa := La / q
  set ra := La % q
  set z := modSub x y q
  rcases add_modSub_cases hx hy with ⟨_, hyz⟩ | ⟨hxy, hyz⟩
  · have hq1 : qa * (q - 1 - y) + qa * (q - 1 - z) = qa * (2 * q - 2 - x) := by
      have : (q - 1 - y) + (q - 1 - z) = 2 * q - 2 - x := by omega
      rw [← Nat.mul_add, this]
    split_ifs with hxeq
    · have : qa * (q - 1) ≤ qa * (2 * q - 2 - x) := Nat.mul_le_mul_left qa (by omega)
      omega
    · have : qa * (q - 2 - x) ≤ qa * (2 * q - 2 - x) := Nat.mul_le_mul_left qa (by omega)
      omega
  · have hq1 : qa * (q - 1 - y) + qa * (q - 1 - z) = qa * (q - 2 - x) := by
      have : (q - 1 - y) + (q - 1 - z) = q - 2 - x := by omega
      rw [← Nat.mul_add, this]
    split_ifs with hxeq
    · omega
    · omega

/-- **Lemma `L3.2` (Part A — Exact Legendre Indicator Expansion):**
For any prime `p`, `1 ≤ i < j ≤ n / 2`, `La < i`, `Lb < i`, and `b` with `Nat.log p n < b`:
`psiP p n i j La Lb E = ∑ r ∈ Ico 1 b, deltaQ i La Lb E (p ^ r) n j`. -/
theorem L3_2_legendre_expansion {p n i j La Lb E b : ℕ}
    (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hLa : La < i) (hLb : Lb < i) (hb : Nat.log p n < b) :
    psiP p n i j La Lb E = ∑ r ∈ Finset.Ico 1 b, deltaQ i La Lb E (p ^ r) n j := by
  have hin : i ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have hlog_le : ∀ a : ℕ, a ≤ n → Nat.log p a < b := fun a ha =>
    lt_of_le_of_lt (Nat.log_mono_right ha) hb
  -- Expand factorization of triR
  have hP1_ne : (∏ m ∈ Finset.Icc 1 La, Nat.choose j m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have hP2_ne : (∏ m ∈ Finset.Icc 1 La, Nat.choose (n - j) m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have hP3_ne : (∏ m ∈ Finset.Icc 1 Lb, Nat.choose (n - i + m) m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'
  have htri_fac : (triR n i j La Lb).factorization p =
      (∑ m ∈ Finset.Icc 1 La, (Nat.choose j m).factorization p) +
      (∑ m ∈ Finset.Icc 1 La, (Nat.choose (n - j) m).factorization p) +
      (∑ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m).factorization p) := by
    unfold triR
    rw [Nat.factorization_mul (mul_ne_zero hP1_ne hP2_ne) hP3_ne,
        Nat.factorization_mul hP1_ne hP2_ne]
    simp only [Finsupp.add_apply]
    rw [factorization_finset_prod p (fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'),
        factorization_finset_prod p (fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne'),
        factorization_finset_prod p (fun m hm => (Nat.choose_pos (by rw [Finset.mem_Icc] at hm; omega)).ne')]
  -- Helper: double sum swap for card of filtered sets
  have hswap_j : ∑ m ∈ Finset.Icc 1 La, (Nat.choose j m).factorization p =
      ∑ r ∈ Finset.Ico 1 b, fInd La (p ^ r) (j % p ^ r) := by
    trans ∑ m ∈ Finset.Icc 1 La, ∑ r ∈ Finset.Ico 1 b, if j % p ^ r < m % p ^ r then 1 else 0
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [factorization_choose_eq_card_mod_lt hp (by omega) (hlog_le j hjn_le), Finset.card_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      unfold fInd
      rw [Finset.card_filter]
  have hswap_nj : ∑ m ∈ Finset.Icc 1 La, (Nat.choose (n - j) m).factorization p =
      ∑ r ∈ Finset.Ico 1 b, fInd La (p ^ r) (modSub n j (p ^ r)) := by
    trans ∑ m ∈ Finset.Icc 1 La, ∑ r ∈ Finset.Ico 1 b, if (n - j) % p ^ r < m % p ^ r then 1 else 0
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [factorization_choose_eq_card_mod_lt hp (by omega) (hlog_le (n - j) (Nat.sub_le n j)),
          Finset.card_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [modSub_eq_sub_mod (pow_pos hp.pos r) hjn_le]
      unfold fInd
      rw [Finset.card_filter]
  have hswap_ni : ∑ m ∈ Finset.Icc 1 Lb, (Nat.choose (n - i + m) m).factorization p =
      ∑ r ∈ Finset.Ico 1 b, gInd Lb (p ^ r) (modSub n i (p ^ r)) := by
    trans ∑ m ∈ Finset.Icc 1 Lb, ∑ r ∈ Finset.Ico 1 b, if (n - i + m) % p ^ r < m % p ^ r then 1 else 0
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [factorization_choose_eq_card_mod_lt hp (by omega) (hlog_le (n - i + m) (by omega)),
          Finset.card_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      have hmod_eq : ∀ m, (n - i + m) % p ^ r = (modSub n i (p ^ r) + m) % p ^ r := by
        intro m
        rw [← modSub_eq_sub_mod (pow_pos hp.pos r) hin]
        symm
        rw [Nat.add_mod ((n - i) % p ^ r) m, Nat.mod_mod, ← Nat.add_mod]
      unfold gInd
      simp_rw [hmod_eq]
      rw [Finset.card_filter]
  have hchoose_i : (Nat.choose n i).factorization p =
      ∑ r ∈ Finset.Ico 1 b, if n % p ^ r < i % p ^ r then 1 else 0 := by
    rw [factorization_choose_eq_card_mod_lt hp hin hb, Finset.card_filter]
  unfold psiP deltaQ
  rw [htri_fac, hswap_j, hswap_nj, hswap_ni, hchoose_i]
  push_cast
  rw [Finset.mul_sum, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> ring

/-- **Lemma `L3.2` (Part B — Sharp Algebraic Level-1 Annihilation, Fix #1):**
For ALL `i ≥ 3`, `La < i`, `Lb < i`, `E = 2 * La + Lb - (i - 1)`, and ANY `p` with
`max La Lb < p ∧ p ≤ i` (covering BOTH `max(La, Lb) < p < i` AND strict `p = i`):
`deltaQ i La Lb E p x y ≤ 0` for ALL `x, y : ℕ`. -/
theorem L3_2_level1_annihilation {i La Lb p x y : ℕ}
    (hLa_p : La < p) (hLb_p : Lb < p) (hpi : p ≤ i) :
    deltaQ i La Lb (2 * La + Lb - (i - 1)) p x y ≤ 0 := by
  have hp_pos : 0 < p := by omega
  unfold deltaQ
  set xr := x % p
  set yr := y % p
  have hxr : xr < p := Nat.mod_lt x hp_pos
  have hyr : yr < p := Nat.mod_lt y hp_pos
  by_cases hlt : xr < i % p
  · simp only [hlt, ↓reduceIte]
    have hqi : 1 ≤ i / p := Nat.div_pos hpi hp_pos
    have hi_div : i = p * (i / p) + i % p := (Nat.div_add_mod i p).symm
    have hff : minFFLb La p xr ≤ fInd La p yr + fInd La p (modSub x y p) := by
      have h1 : modSub x y p = modSub xr yr p := by
        simp [modSub, xr, yr]
      rw [h1]
      exact minFFLb_le hp_pos hxr hyr
    have hmin_ge : (2 * (La : ℤ) - (p : ℤ) - (xr : ℤ)) ≤ (minFFLb La p xr : ℤ) := by
      unfold minFFLb
      dsimp only
      rw [Nat.div_eq_of_lt hLa_p, Nat.mod_eq_of_lt hLa_p]
      split_ifs <;> omega
    have hmod_xi : modSub x i p = p + xr - i % p := by
      unfold modSub
      have h1 : x % p + p - i % p = p + xr - i % p := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega : p + xr - i % p < p)
    have hg_eq : gInd Lb p (modSub x i p) = Lb + xr + 1 - i % p := by
      rw [gInd_eq_closed Lb p (modSub x i p) hp_pos (modSub_lt hp_pos)]
      unfold gClosed
      rw [Nat.div_eq_of_lt hLb_p, Nat.mod_eq_of_lt hLb_p, hmod_xi]
      omega
    have hg_ge : (Lb : ℤ) + (xr : ℤ) + 1 - (i % p : ℤ) ≤ (gInd Lb p (modSub x i p) : ℤ) := by
      rw [hg_eq]; omega
    have hqi_p : (p : ℤ) ≤ ((p * (i / p) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right p hqi
    have hi_z : (i : ℤ) = ((p * (i / p) : ℕ) : ℤ) + (i % p : ℤ) := by exact_mod_cast hi_div
    omega
  · simp only [hlt, ↓reduceIte]
    omega

/-- Immediate algebraic corollary: for `max La Lb < p ≤ i` (`p.Prime`),
`psiP p n i j La Lb E ≤ E * (Nat.log p n - 1)` with ZERO table computation! -/
theorem L3_2_psiP_le_of_level1_annihilation {p n i j La Lb : ℕ}
    (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hLa : La < i) (hLb : Lb < i) (hLa_p : La < p) (hLb_p : Lb < p) (hpi : p ≤ i) :
    let E := 2 * La + Lb - (i - 1)
    psiP p n i j La Lb E ≤ (E : ℤ) * ((Nat.log p n - 1 : ℕ) : ℤ) := by
  intro E
  set k := Nat.log p n
  rw [L3_2_legendre_expansion (b := k + 1) hp hi hij hjn hLa hLb (Nat.lt_succ_self k)]
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsplit : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : deltaQ i La Lb E (p ^ 1) n j ≤ 0 := by
      simpa only [pow_one] using L3_2_level1_annihilation (x := n) (y := j) hLa_p hLb_p hpi
    have hrest : ∑ r ∈ Finset.Ico 2 (k + 1), deltaQ i La Lb E (p ^ r) n j ≤
        ∑ _r ∈ Finset.Ico 2 (k + 1), (E : ℤ) := by
      apply Finset.sum_le_sum
      intro r _
      unfold deltaQ
      split_ifs <;> omega
    have hcard : ∑ _r ∈ Finset.Ico 2 (k + 1), (E : ℤ) = (E : ℤ) * ((k - 1 : ℕ) : ℤ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
      have : k + 1 - 2 = k - 1 := by omega
      rw [this]
    linarith

/-! ## Part 3: Lemma `L3.3` (Joint Mod-`p^M` Profile Bound `Phi_p(k)`, Fix #3, Monotonicity & `K_lin`) -/

/-- Exact asymptotic slope `s_p^+(x) = max(0, E - max(0, Lb - (i - 1 - x)))` in `ℕ`. -/
def sPlus (i Lb E x : ℕ) : ℕ := E - (Lb - (i - 1 - x))

/-- Maximum of a function `f : ℕ → ℤ` over `0, 1, ..., m - 1` (for `m ≥ 1`). -/
def maxRangeZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => f 0
  | m + 2 => max (maxRangeZ f (m + 1)) (f (m + 1))

lemma le_maxRangeZ (f : ℕ → ℤ) : ∀ {m x : ℕ}, x < m → f x ≤ maxRangeZ f m := by
  intro m
  induction m with
  | zero => intro x hx; omega
  | succ m ih =>
    intro x hx
    cases m with
    | zero =>
      have : x = 0 := by omega
      subst this; exact le_rfl
    | succ m' =>
      dsimp only [maxRangeZ]
      by_cases hlt : x < m' + 1
      · exact le_trans (ih hlt) (le_max_left _ _)
      · have : x = m' + 1 := by omega
        subst this; exact le_max_right _ _

lemma maxRangeZ_le (f : ℕ → ℤ) (C : ℤ) :
    ∀ {m : ℕ}, 1 ≤ m → (∀ x < m, f x ≤ C) → maxRangeZ f m ≤ C := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hle
    cases m with
    | zero => exact hle 0 (by omega)
    | succ m' =>
      dsimp only [maxRangeZ]
      exact max_le (ih (by omega) fun x hx => hle x (by omega)) (hle (m' + 1) (by omega))

lemma maxRangeZ_mono {f g : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m) (hfg : ∀ x < m, f x ≤ g x) :
    maxRangeZ f m ≤ maxRangeZ g m :=
  maxRangeZ_le f _ hm fun x hx => le_trans (hfg x hx) (le_maxRangeZ g hx)

/-- Finite integer profile bound `Φ_p(k)` with Fix #3 `Option ℤ` (`none` = `-∞` when `Q_p = i`). -/
def phiP (i Lb E M : ℕ) (B_ub : ℕ → ℤ) (C_const : Option ℤ) (k : ℕ) : ℤ :=
  let core := maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k - M : ℕ) : ℤ)) i
  match C_const with
  | none => core
  | some c => max c core

lemma phiP_mono (i Lb E M : ℕ) (hi : 1 ≤ i) (B_ub : ℕ → ℤ) (C_const : Option ℤ) :
    Monotone (phiP i Lb E M B_ub C_const) := by
  intro k1 k2 hk
  unfold phiP
  have hcore : maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k1 - M : ℕ) : ℤ)) i ≤
      maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k2 - M : ℕ) : ℤ)) i := by
    apply maxRangeZ_mono hi
    intro x _
    have hsub : ((k1 - M : ℕ) : ℤ) ≤ ((k2 - M : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le_sub_right hk M
    have hs_nn : (0 : ℤ) ≤ (sPlus i Lb E x : ℤ) := Int.natCast_nonneg _
    linarith [mul_le_mul_of_nonneg_left hsub hs_nn]
  cases C_const with
  | none => exact hcore
  | some c => exact max_le_max_left c hcore

private lemma deltaQ_mod_pow {i La Lb E p M r x y : ℕ} (_hp : 0 < p) (hr : r ≤ M) :
    deltaQ i La Lb E (p ^ r) (x % p ^ M) (y % p ^ M) = deltaQ i La Lb E (p ^ r) x y := by
  have hdvd : p ^ r ∣ p ^ M := Nat.pow_dvd_pow p hr
  unfold deltaQ
  rw [Nat.mod_mod_of_dvd x hdvd, Nat.mod_mod_of_dvd y hdvd, modSub_of_dvd hdvd]
  have hxi : modSub (x % p ^ M) i (p ^ r) = modSub x i (p ^ r) := by
    unfold modSub; rw [Nat.mod_mod_of_dvd x hdvd]
  rw [hxi]

/-- **Lemma `L3.3` (Main Profile Upper Bound — handles `n < Q`, `n ≥ Q`, and Fix #3 `Q = i`):** -/
theorem L3_3_profile_bound {p n i j La Lb E M : ℕ}
    {B_ub : ℕ → ℤ} {C_const : Option ℤ}
    (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hLa : La < i) (hLb : Lb < i) (hM : 1 ≤ M) (hQ : i ≤ p ^ M)
    (hB_lt : ∀ x < i, ∀ y < p ^ M, (∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) x y) ≤ B_ub x)
    (hC_ge : ∀ x, i ≤ x → x < p ^ M → ∃ c : ℤ, C_const = some c ∧
      ∀ y < p ^ M, (∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) x y) ≤ c) :
    psiP p n i j La Lb E ≤ phiP i Lb E M B_ub C_const (Nat.log p n) := by
  set Q := p ^ M
  set k := Nat.log p n
  set xM := n % Q
  set yM := j % Q
  have hQ_pos : 0 < Q := pow_pos hp.pos M
  have hxM_lt : xM < Q := Nat.mod_lt n hQ_pos
  have hyM_lt : yM < Q := Nat.mod_lt j hQ_pos
  have hni_le : i ≤ n := by omega
  have hjn_le : j ≤ n := by omega
  have h2i_lt : i < n := by omega
  -- Case 1: n < Q (implies xM = n ≥ i, vacuous if Q = i)
  by_cases hnQ : n < Q
  · have hxM_eq : xM = n := Nat.mod_eq_of_lt hnQ
    have hyM_eq : yM = j := Nat.mod_eq_of_lt (lt_of_le_of_lt hjn_le hnQ)
    have hixM : i ≤ xM := by omega
    obtain ⟨c, hC_eq, hc_bound⟩ := hC_ge xM hixM hxM_lt
    -- Expand psiP up to max (k + 1) (M + 1) = M + 1 (since n < p^M implies k < M)
    have hk_lt_M : k < M := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hnQ
    rw [L3_2_legendre_expansion (b := M + 1) hp hi hij hjn hLa hLb (by omega)]
    have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    have hle_c : ∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) n j ≤ c := by
      rw [← hxM_eq, ← hyM_eq]
      exact hc_bound yM hyM_lt
    unfold phiP
    rw [hC_eq]
    exact le_trans hle_c (le_max_left c _)
  · -- Case 2: Q ≤ n, hence M ≤ k = Nat.log p n
    push Not at hnQ
    have hM_le_k : M ≤ k := Nat.le_log_of_pow_le hp.one_lt hnQ
    rw [L3_2_legendre_expansion (b := k + 1) hp hi hij hjn hLa hLb (Nat.lt_succ_self k)]
    have hsplit : Finset.Ico 1 (k + 1) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) k := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) k) := by
      rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow_eq : ∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) n j =
        ∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) xM yM := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      exact (deltaQ_mod_pow hp.pos hr.2).symm
    by_cases hxM_i : i ≤ xM
    · -- Subcase 2a: i ≤ xM < Q -> for all r > M, n % p^r ≥ xM ≥ i = i % p^r, so deltaQ ≤ 0
      obtain ⟨c, hC_eq, hc_bound⟩ := hC_ge xM hxM_i hxM_lt
      have hlow_le : ∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) n j ≤ c := by
        rw [hlow_eq]; exact hc_bound yM hyM_lt
      have hhigh_le : ∑ r ∈ Finset.Icc (M + 1) k, deltaQ i La Lb E (p ^ r) n j ≤ 0 := by
        apply Finset.sum_nonpos
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hpr_ge_Q : Q ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
        have hpr_gt_i : i < p ^ r := by
          have : p ^ M < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        have hxM_le_mod : xM ≤ n % p ^ r := by
          have hdvd : Q ∣ p ^ r := Nat.pow_dvd_pow p (by omega)
          rw [show xM = (n % p ^ r) % Q from (Nat.mod_mod_of_dvd n hdvd).symm]
          exact Nat.mod_le _ _
        unfold deltaQ
        have hnotlt : ¬ (n % p ^ r < i) := by omega
        rw [Nat.mod_eq_of_lt hpr_gt_i]
        simp only [hnotlt, ↓reduceIte]
        omega
      unfold phiP
      rw [hC_eq]
      exact le_trans (by linarith) (le_max_left c _)
    · -- Subcase 2b: xM < i -> analyze each level r ∈ [M + 1, k]
      push Not at hxM_i
      have hlow_le : ∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) n j ≤ B_ub xM := by
        rw [hlow_eq]; exact hB_lt xM hxM_i yM hyM_lt
      -- For every r ∈ [M + 1, k], deltaQ(p^r, n, j) ≤ sPlus i Lb E xM!
      -- Why? If n % p^r ≥ i then deltaQ ≤ 0 ≤ sPlus; if n % p^r < i, then since
      -- (n % p^r) % Q = xM and xM < i ≤ Q, we MUST have n % p^r = xM!
      -- Wait: check that! If n % p^r < i ≤ Q, then n % p^r < Q, so (n % p^r) % Q = n % p^r!
      -- Thus n % p^r = xM IMMEDIATELY — WE DON'T EVEN NEED v_p(n - xM)!!
      have hhigh_le : ∑ r ∈ Finset.Icc (M + 1) k, deltaQ i La Lb E (p ^ r) n j ≤
          (sPlus i Lb E xM : ℤ) * ((k - M : ℕ) : ℤ) := by
        calc ∑ r ∈ Finset.Icc (M + 1) k, deltaQ i La Lb E (p ^ r) n j
            ≤ ∑ _r ∈ Finset.Icc (M + 1) k, (sPlus i Lb E xM : ℤ) := by
              apply Finset.sum_le_sum
              intro r hr
              rw [Finset.mem_Icc] at hr
              have hpr_gt_Q : Q < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
              have hpr_gt_i : i < p ^ r := by omega
              have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
              unfold deltaQ
              rw [Nat.mod_eq_of_lt hpr_gt_i]
              by_cases hnr : n % p ^ r < i
              · simp only [hnr, ↓reduceIte]
                have hnr_eq : n % p ^ r = xM := by
                  have hdvd : Q ∣ p ^ r := Nat.pow_dvd_pow p (by omega)
                  have h1 : (n % p ^ r) % Q = xM := Nat.mod_mod_of_dvd n hdvd
                  rw [Nat.mod_eq_of_lt (by omega : n % p ^ r < Q)] at h1
                  exact h1
                have hmod_ni : modSub n i (p ^ r) = p ^ r + xM - i := by
                  unfold modSub
                  rw [hnr_eq, Nat.mod_eq_of_lt hpr_gt_i]
                  have h1 : xM + p ^ r - i = p ^ r + xM - i := by omega
                  rw [h1]
                  exact Nat.mod_eq_of_lt (by omega : p ^ r + xM - i < p ^ r)
                have hg_eq : gInd Lb (p ^ r) (modSub n i (p ^ r)) = Lb - (i - 1 - xM) := by
                  rw [gInd_eq_closed Lb (p ^ r) (modSub n i (p ^ r)) hpr_pos (modSub_lt hpr_pos)]
                  unfold gClosed
                  rw [Nat.div_eq_of_lt (by omega : Lb < p ^ r),
                      Nat.mod_eq_of_lt (by omega : Lb < p ^ r), hmod_ni]
                  omega
                rw [hg_eq]
                unfold sPlus
                omega
              · simp only [hnr, ↓reduceIte]
                omega
          _ = (sPlus i Lb E xM : ℤ) * ((k - M : ℕ) : ℤ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
              congr 1; omega
      have hcore_ge : B_ub xM + (sPlus i Lb E xM : ℤ) * ((k - M : ℕ) : ℤ) ≤
          maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k - M : ℕ) : ℤ)) i :=
        le_maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k - M : ℕ) : ℤ)) hxM_i
      unfold phiP
      cases C_const with
      | none => linarith
      | some c => exact le_trans (by linarith) (le_max_right c _)

/-- **Lemma `L3.3` (Asymptotic Linearization above `K_lin`):**
For all `k ≥ K_lin`, `phiP i Lb E M B_ub C_const k ≤ E * k - (E * M - B_star)`. -/
theorem L3_3_phiP_linear {i Lb E M K_lin : ℕ} {B_ub : ℕ → ℤ} {C_const : Option ℤ} {B_star : ℤ}
    (hi : 1 ≤ i) (hMK : M ≤ K_lin)
    (hC_lin : ∀ c, C_const = some c → c ≤ B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ))
    (hB_lin : ∀ x < i, B_ub x + (sPlus i Lb E x : ℤ) * ((K_lin - M : ℕ) : ℤ) ≤
      B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ)) :
    ∀ k ≥ K_lin, phiP i Lb E M B_ub C_const k ≤ (E : ℤ) * (k : ℤ) - ((E : ℤ) * (M : ℤ) - B_star) := by
  intro k hk
  have hRHS_eq : (E : ℤ) * (k : ℤ) - ((E : ℤ) * (M : ℤ) - B_star) =
      B_star + (E : ℤ) * ((k - M : ℕ) : ℤ) := by
    have : ((k - M : ℕ) : ℤ) = (k : ℤ) - (M : ℤ) := by omega
    rw [this]; ring
  rw [hRHS_eq]
  have hcore : maxRangeZ (fun x => B_ub x + (sPlus i Lb E x : ℤ) * ((k - M : ℕ) : ℤ)) i ≤
      B_star + (E : ℤ) * ((k - M : ℕ) : ℤ) := by
    apply maxRangeZ_le _ _ hi
    intro x hx
    have hx_lin := hB_lin x hx
    have hs_le : (sPlus i Lb E x : ℤ) ≤ (E : ℤ) := by
      unfold sPlus; exact_mod_cast Nat.sub_le E _
    have hdiff_nn : (0 : ℤ) ≤ ((k - M : ℕ) : ℤ) - ((K_lin - M : ℕ) : ℤ) := by omega
    nlinarith
  unfold phiP
  cases hC : C_const with
  | none => exact hcore
  | some c =>
    refine max_le ?_ hcore
    have hc := hC_lin c hC
    have hle : ((K_lin - M : ℕ) : ℤ) ≤ ((k - M : ℕ) : ℤ) := by omega
    nlinarith

/-! ## Part 4: Level-by-Level Sound Closed-Form Upper Bound (Zero `y`-Looping!) -/

/-- Level-`q` upper bound using `fInd`/`gInd` closed form and `minFFLb` (zero `y`-looping!). -/
def deltaQLevelUb (i La Lb E q x : ℕ) : ℤ :=
  let xr := x % q
  (if xr < i % q then (E : ℤ) else 0) -
  (minFFLb La q xr : ℤ) -
  (gClosed Lb q (modSub xr i q) : ℤ)

lemma deltaQ_le_deltaQLevelUb {i La Lb E q x y : ℕ} (hq : 0 < q) :
    deltaQ i La Lb E q x y ≤ deltaQLevelUb i La Lb E q x := by
  unfold deltaQ deltaQLevelUb
  dsimp only
  have hx : x % q < q := Nat.mod_lt x hq
  have hy : y % q < q := Nat.mod_lt y hq
  have hff : minFFLb La q (x % q) ≤ fInd La q (y % q) + fInd La q (modSub x y q) := by
    have h1 : modSub x y q = modSub (x % q) (y % q) q := by simp [modSub]
    rw [h1]
    exact minFFLb_le hq hx hy
  have hg : gInd Lb q (modSub x i q) = gClosed Lb q (modSub (x % q) i q) := by
    rw [modSub_mod_left]
    exact gInd_eq_closed Lb q (modSub x i q) hq (modSub_lt hq)
  rw [hg]
  omega

/-- Sum of `deltaQLevelUb` over `r = 1, ..., M` (for `x < i`). -/
def levelSumUb (i La Lb E p : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | M + 1, x => levelSumUb i La Lb E p M x + deltaQLevelUb i La Lb E (p ^ (M + 1)) x

lemma sum_deltaQ_le_levelSumUb {i La Lb E p M x y : ℕ} (hp : 0 < p) :
    (∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) x y) ≤ levelSumUb i La Lb E p M x := by
  induction M with
  | zero => simp [levelSumUb]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), levelSumUb, add_comm]
    exact add_le_add ih (deltaQ_le_deltaQLevelUb (pow_pos hp (M + 1)))

/-- For `x ≥ i` and `i ≤ p^M`, the top level `r = M` has `deltaQ ≤ 0`, so `∑_{r=1}^M deltaQ`
is bounded by `levelSumUb ... (M - 1) (x % p^(M-1))` — only `O(p^{M-1})` work instead of `O(p^M)`! -/
lemma sum_deltaQ_ge_i_le_levelSumUb_pred {i La Lb E p M x y : ℕ}
    (hp : 0 < p) (hM : 1 ≤ M) (hQ : i ≤ p ^ M) (hix : i ≤ x) (hxQ : x < p ^ M) :
    (∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (p ^ r) x y) ≤
      levelSumUb i La Lb E p (M - 1) (x % p ^ (M - 1)) := by
  have hsplit : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have htop : deltaQ i La Lb E (p ^ M) x y ≤ 0 := by
    unfold deltaQ
    by_cases hEq : i = p ^ M
    · omega
    · have hnotlt : ¬ (x < i) := by omega
      rw [Nat.mod_eq_of_lt hxQ, Nat.mod_eq_of_lt (by omega : i < p ^ M)]
      simp only [hnotlt, ↓reduceIte]
      omega
  have hlow : ∑ r ∈ Finset.Icc 1 (M - 1), deltaQ i La Lb E (p ^ r) x y ≤
      levelSumUb i La Lb E p (M - 1) (x % p ^ (M - 1)) := by
    have heq : ∑ r ∈ Finset.Icc 1 (M - 1), deltaQ i La Lb E (p ^ r) x y =
        ∑ r ∈ Finset.Icc 1 (M - 1), deltaQ i La Lb E (p ^ r) (x % p ^ (M - 1)) (y % p ^ (M - 1)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      exact (deltaQ_mod_pow hp hr.2).symm
    rw [heq]
    exact sum_deltaQ_le_levelSumUb hp
  linarith

/-! ## Part 5: Pure-Mathlib `log C(n, i)` Lower Bounds & General `L2.5` `Phi` Lower Bound -/

/-- Elementary bound `Real.log (1 - x) ≥ -x / (1 - x)` for `0 ≤ x < 1`. -/
lemma log_one_sub_ge_neg_div {x : ℝ} (hx1 : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hinv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [ne_of_gt hpos]
    ring
  rw [heq] at hinv
  rw [neg_div]
  linarith

/-- Linear-error lower bound on `log C(n, i)` used for finite-range certificates (`L3.4`):
`log C(n, i) ≥ i * log n - log(i!) - i * (i - 1) / (2 * (n - i + 1))`. -/
lemma log_choose_ge_linear_err {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (i : ℝ) * Real.log (n : ℝ) - Real.log (i.factorial : ℝ) -
      (i : ℝ) * ((i : ℝ) - 1) / (2 * ((n : ℝ) - (i : ℝ) + 1)) ≤
      Real.log (Nat.choose n i : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) + 1 := by
    have : (i : ℝ) < (n : ℝ) := by exact_mod_cast hin
    linarith
  have hdesc_eq : (n.descFactorial i : ℝ) = (i.factorial : ℝ) * (Nat.choose n i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n i
  have hlog_choose : Real.log (Nat.choose n i : ℝ) =
      (∑ t ∈ Finset.range i, Real.log ((n - t : ℕ) : ℝ)) - Real.log (i.factorial : ℝ) := by
    have hc_ne : (Nat.choose n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (le_of_lt hin)).ne'
    have hf_ne : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hlog_d : Real.log (n.descFactorial i : ℝ) =
        Real.log (i.factorial : ℝ) + Real.log (Nat.choose n i : ℝ) := by
      rw [hdesc_eq, Real.log_mul hf_ne hc_ne]
    have hprod_log : Real.log (n.descFactorial i : ℝ) =
        ∑ t ∈ Finset.range i, Real.log ((n - t : ℕ) : ℝ) := by
      rw [descFactorial_eq_prod_range, Nat.cast_prod, Real.log_prod]
      intro t ht
      have hti : t < i := Finset.mem_range.mp ht
      exact_mod_cast (by omega : n - t ≠ 0)
    linarith
  have hterm : ∀ t ∈ Finset.range i,
      Real.log (n : ℝ) - (t : ℝ) / ((n : ℝ) - (i : ℝ) + 1) ≤ Real.log ((n - t : ℕ) : ℝ) := by
    intro t ht
    have hti : t < i := Finset.mem_range.mp ht
    have htn_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
      have : (t : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : t < n)
      linarith
    have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) * (1 - (t : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : t ≤ n)]
      field_simp [ne_of_gt hn_pos]
    rw [hcast, Real.log_mul (ne_of_gt hn_pos) (by
      have : (t : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : t < n))
      linarith)]
    have h1 := log_one_sub_ge_neg_div (x := (t : ℝ) / (n : ℝ))
      ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : t < n)))
    have hdiv_eq : -((t : ℝ) / (n : ℝ)) / (1 - (t : ℝ) / (n : ℝ)) = -(t : ℝ) / ((n : ℝ) - (t : ℝ)) := by
      have hsub_ne : (n : ℝ) - (t : ℝ) ≠ 0 := ne_of_gt htn_pos
      have h1_ne : 1 - (t : ℝ) / (n : ℝ) ≠ 0 := by
        have : (t : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : t < n))
        linarith
      field_simp [ne_of_gt hn_pos, hsub_ne, h1_ne]
    rw [hdiv_eq] at h1
    have hle_den : (n : ℝ) - (i : ℝ) + 1 ≤ (n : ℝ) - (t : ℝ) := by
      have : (t : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ i)
      linarith
    have hfrac_le : (t : ℝ) / ((n : ℝ) - (t : ℝ)) ≤ (t : ℝ) / ((n : ℝ) - (i : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg t) hni_pos hle_den
    rw [neg_div] at h1
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div] at hsum
  have hsum_t : ∑ t ∈ Finset.range i, (t : ℝ) = (i : ℝ) * ((i : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ t ∈ Finset.range i, t = i * (i - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have hcast : ((2 * ∑ t ∈ Finset.range i, t : ℕ) : ℝ) = ((i * (i - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hi] at hcast
    linarith
  rw [hsum_t, div_div] at hsum
  linarith

/-- Pairing inequality `(∏_{t=0}^{i-1} (n - t))^2 ≥ (n * (n - i + 1))^i`. -/
lemma pairing_descFactorial_sq_ge (n i : ℕ) (hin : i ≤ n) :
    (n * (n - i + 1)) ^ i ≤ (n.descFactorial i) ^ 2 := by
  rw [descFactorial_eq_prod_range, sq]
  have hrev : ∏ t ∈ Finset.range i, (n - t) = ∏ t ∈ Finset.range i, (n - (i - 1 - t)) := by
    refine Finset.prod_bij (fun t _ => i - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb; exact ⟨i - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht; rw [Finset.mem_range] at ht; congr 1; omega
  conv_rhs => rhs; rw [hrev]
  rw [← Finset.prod_mul_distrib, show (n * (n - i + 1)) ^ i = ∏ _t ∈ Finset.range i, (n * (n - i + 1)) by simp]
  apply Finset.prod_le_prod
  intro t ht
  have hti : t < i := Finset.mem_range.mp ht
  have h1 : t ≤ n := by omega
  have h2 : i - 1 - t ≤ n := by omega
  have h3 : i ≤ n + 1 := by omega
  zify [h1, h2, hin, hti]
  have hsub : ((i - 1 - t : ℕ) : ℤ) = (i : ℤ) - 1 - (t : ℤ) := by omega
  rw [hsub]
  nlinarith [show (0 : ℤ) ≤ (t : ℤ) * ((i : ℤ) - 1 - (t : ℤ)) by
    have : 0 ≤ (i : ℤ) - 1 - (t : ℤ) := by omega
    positivity]

/-- Pairing log bound on `C(n, i)`:
`log C(n, i) ≥ i * log n + (i / 2) * log (1 - (i - 1) / n) - log (i!)`. -/
lemma log_choose_ge_pairing {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (i : ℝ) * Real.log (n : ℝ) + ((i : ℝ) / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) -
      Real.log (i.factorial : ℝ) ≤ Real.log (Nat.choose n i : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hni_pos : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - i + 1)
  have hpair_r : (((n * (n - i + 1)) ^ i : ℕ) : ℝ) ≤ ((n.descFactorial i ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast pairing_descFactorial_sq_ge n i (le_of_lt hin)
  have hLpos : (0 : ℝ) < (((n * (n - i + 1)) ^ i : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.mul_pos (by omega) (by omega)) i
  have hlog := Real.log_le_log hLpos hpair_r
  have hcast_lhs : (((n * (n - i + 1)) ^ i : ℕ) : ℝ) = ((n : ℝ) * ((n - i + 1 : ℕ) : ℝ)) ^ i := by
    rw [Nat.cast_pow, Nat.cast_mul]
  have hcast_rhs : ((n.descFactorial i ^ 2 : ℕ) : ℝ) = (n.descFactorial i : ℝ) ^ 2 := by
    rw [Nat.cast_pow]
  rw [hcast_lhs, hcast_rhs, Real.log_pow, Real.log_pow,
      Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hni_pos)] at hlog
  have hsub_eq : ((n - i + 1 : ℕ) : ℝ) = (n : ℝ) * (1 - ((i : ℝ) - 1) / (n : ℝ)) := by
    have h1 : ((n - i + 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hin), Nat.cast_one]
    rw [h1]; field_simp [ne_of_gt hn_pos]; ring
  have h1sub_pos : 0 < 1 - ((i : ℝ) - 1) / (n : ℝ) := by
    have hi_lt_r : (i : ℝ) < (n : ℝ) := by exact_mod_cast hin
    have : ((i : ℝ) - 1) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  rw [hsub_eq, Real.log_mul (ne_of_gt hn_pos) (ne_of_gt h1sub_pos)] at hlog
  have hdesc_eq : (n.descFactorial i : ℝ) = (i.factorial : ℝ) * (Nat.choose n i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n i
  have hlog_d : Real.log (n.descFactorial i : ℝ) =
      Real.log (i.factorial : ℝ) + Real.log (Nat.choose n i : ℝ) := by
    rw [hdesc_eq, Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero i)
        (by exact_mod_cast (Nat.choose_pos (le_of_lt hin)).ne')]
  rw [hlog_d] at hlog
  push_cast at hlog
  linarith

/-- Exact mod-3 residue inequalities for `L = 2 * i / 3`, `E = 3 * L - i + 1` (`i ≥ 4`). -/
lemma residue_bounds_mod3 {i : ℕ} (hi : 4 ≤ i) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    0 < E ∧ L < i ∧ 1 ≤ L ∧
    4 * i * E < 9 * L * (L + 1) ∧
    9 * L * (L + 1) ≤ (4 * i + 2) * E ∧
    3 * L ≤ 2 * E ∧
    2 * i * E ≤ 3 * L * (i + 1) ∧
    4 * E * i ≤ (4 * E * i - 9 * L * L) * (i + 1) ∧
    9 * L * L ≤ 4 * E * i := by
  intro L E
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  set q := i / 3
  have hi_eq : i = 3 * q + i % 3 := by omega
  rcases hmod with h0 | h1 | h2
  · have hq : 2 ≤ q := by omega
    have hiq : i = 3 * q := by omega
    have hL : L = 2 * q := by dsimp only [L]; omega
    have hE : E = 3 * q + 1 := by dsimp only [E]; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]
      have hsub : 4 * (3 * q + 1) * (3 * q) - 9 * (2 * q) * (2 * q) = 12 * q :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
  · have hq : 1 ≤ q := by omega
    have hiq : i = 3 * q + 1 := by omega
    have hL : L = 2 * q := by dsimp only [L]; omega
    have hE : E = 3 * q := by dsimp only [E]; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]
      have hsub : 4 * (3 * q) * (3 * q + 1) - 9 * (2 * q) * (2 * q) = 12 * q :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
  · have hq : 1 ≤ q := by omega
    have hiq : i = 3 * q + 2 := by omega
    have hL : L = 2 * q + 1 := by dsimp only [L]; omega
    have hE : E = 3 * q + 2 := by dsimp only [E]; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]; nlinarith
    · rw [hiq, hL, hE]
      have hsub : 4 * (3 * q + 2) * (3 * q + 2) - 9 * (2 * q + 1) * (2 * q + 1) = 12 * q + 7 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub]; nlinarith
    · rw [hiq, hL, hE]; nlinarith

/-- Closed-form monotone remainder `R_lb(x)` for the general `L2.5` lower bound. -/
noncomputable def R_lb (x : ℝ) : ℝ :=
  (1 / 2 - 1 / (x + 1)) * Real.log x +
  (Real.log (2 / 3) + Real.log (2 * Real.pi) / 2 - 1) -
  (1 + Real.log (2 / 3)) / (x + 1) -
  x / (x ^ 2 - 1) -
  1 / (12 * x)

lemma log_ge_of_lnBounds {m : ℕ} {c : ℤ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 81)
    (hc : c ≤ (lnBounds m).1) : (c : ℝ) / (SCALE : ℝ) ≤ Real.log (m : ℝ) :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) scale_pos.le) (lnBounds_spec hm1 hm2).1

lemma log_le_of_lnBounds {m : ℕ} {c : ℤ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 81)
    (hc : (lnBounds m).2 ≤ c) : Real.log (m : ℝ) ≤ (c : ℝ) / (SCALE : ℝ) :=
  le_trans (lnBounds_spec hm1 hm2).2 (div_le_div_of_nonneg_right (by exact_mod_cast hc) scale_pos.le)

lemma two_mul_Sa (L : ℕ) : 2 * Sa L = L * (L + 1) := by
  have heven : 2 ∣ L * (L + 1) := by
    rcases Nat.even_or_odd L with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (t + t + 1), by rw [ht]; ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
  exact Nat.mul_div_cancel' heven

/-- Elementary verified numeric bounds on `log (2/3)`, `log (2π)`, `log 2`, and `log 20`. -/
lemma log_2_bounds :
    (693147165 / 1000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693147195 / 1000000000 : ℝ) := by
  have h := ln2_bounds
  have h1 : (LN2_LO : ℝ) / (SCALE : ℝ) = (693147165 / 1000000000 : ℝ) := by
    norm_num [LN2_LO, LN2_LO_NAT, SCALE]
  have h2 : (LN2_HI : ℝ) / (SCALE : ℝ) = (693147195 / 1000000000 : ℝ) := by
    norm_num [LN2_HI, LN2_HI_NAT, SCALE]
  rw [h1, h2] at h
  exact h

private lemma ln3_chk : (1098612000 : ℤ) ≤ (lnBounds 3).1 ∧ (lnBounds 3).2 ≤ (1098612600 : ℤ) := by
  decide

lemma log_3_bounds :
    (1098612000 / 1000000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1098612600 / 1000000000 : ℝ) := by
  have hlo := log_ge_of_lnBounds (m := 3) (c := 1098612000) (by decide) (by decide) ln3_chk.1
  have hhi := log_le_of_lnBounds (m := 3) (c := 1098612600) (by decide) (by decide) ln3_chk.2
  norm_num [SCALE] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma ln20_chk : (2995732000 : ℤ) ≤ (lnBounds 20).1 := by decide

lemma log_20_ge : (2995732000 / 1000000000 : ℝ) ≤ Real.log 20 := by
  have h := log_ge_of_lnBounds (m := 20) (c := 2995732000) (by decide) (by decide) ln20_chk
  norm_num [SCALE] at h
  linarith

lemma log_two_thirds_bounds :
    -(405466 / 1000000 : ℝ) ≤ Real.log (2 / 3) ∧ Real.log (2 / 3) ≤ -(405464 / 1000000 : ℝ) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h2 := log_2_bounds
  have h3 := log_3_bounds
  constructor <;> linarith

private lemma ln_6283184_chk : (15653380000 : ℤ) ≤ (lnBounds 6283184).1 := by decide
private lemma ln_6283186_chk : (lnBounds 6283186).2 ≤ (15653400000 : ℤ) := by decide
private lemma ln_1000000_chk :
    (13815509000 : ℤ) ≤ (lnBounds 1000000).1 ∧ (lnBounds 1000000).2 ≤ (13815512000 : ℤ) := by decide

lemma log_two_pi_bounds :
    (18378 / 10000 : ℝ) ≤ Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) ≤ (18380 / 10000 : ℝ) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; linarith
  have hlo_ratio : Real.log ((6283184 : ℝ) / 1000000) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hhi_ratio : Real.log (2 * Real.pi) ≤ Real.log ((6283186 : ℝ) / 1000000) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div (by norm_num) (by norm_num)] at hlo_ratio hhi_ratio
  have hl1 := log_ge_of_lnBounds (m := 6283184) (c := 15653380000) (by decide) (by decide) ln_6283184_chk
  have hh2 := log_le_of_lnBounds (m := 6283186) (c := 15653400000) (by decide) (by decide) ln_6283186_chk
  have hl3 := log_ge_of_lnBounds (m := 1000000) (c := 13815509000) (by decide) (by decide) ln_1000000_chk.1
  have hh3 := log_le_of_lnBounds (m := 1000000) (c := 13815512000) (by decide) (by decide) ln_1000000_chk.2
  norm_num [SCALE] at hl1 hh2 hl3 hh3
  constructor <;> linarith

/-- `R_lb` is monotone non-decreasing on `[2, ∞)` (every term is increasing in `x`). -/
lemma R_lb_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : R_lb x ≤ R_lb y := by
  unfold R_lb
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have hy2 : 0 < y ^ 2 - 1 := by nlinarith
  have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hcoeff_nn : 0 ≤ 1 / 2 - 1 / (x + 1) := by
    have : 1 / (x + 1) ≤ 1 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hcoeff_le : 1 / 2 - 1 / (x + 1) ≤ 1 / 2 - 1 / (y + 1) := by
    have : 1 / (y + 1) ≤ 1 / (x + 1) := div_le_div_of_nonneg_left (by norm_num) hx1 (by linarith)
    linarith
  have ht1 : (1 / 2 - 1 / (x + 1)) * Real.log x ≤ (1 / 2 - 1 / (y + 1)) * Real.log y :=
    mul_le_mul hcoeff_le hlog_le hlog_x_nn (le_trans hcoeff_nn hcoeff_le)
  have h1ln : 0 ≤ 1 + Real.log (2 / 3) := by linarith [log_two_thirds_bounds.1]
  have ht3 : (1 + Real.log (2 / 3)) / (y + 1) ≤ (1 + Real.log (2 / 3)) / (x + 1) :=
    div_le_div_of_nonneg_left h1ln hx1 (by linarith)
  have ht4 : y / (y ^ 2 - 1) ≤ x / (x ^ 2 - 1) := by
    rw [div_le_div_iff₀ hy2 hx2]
    nlinarith [mul_le_mul_of_nonneg_right hxy (show 0 ≤ x * y - 1 by nlinarith)]
  have ht5 : 1 / (12 * y) ≤ 1 / (12 * x) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

private lemma neg_inv_div_one_sub_inv {x : ℝ} (hx : 1 < x) :
    -(1 / x) / (1 - 1 / x) = -1 / (x - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have h1 : 1 - 1 / x = (x - 1) / x := by field_simp [hx0]
  rw [h1]
  field_simp [hx0, hx1]

private lemma R_lb_eq_expanded {x : ℝ} (hx : 1 < x) :
    R_lb x =
    (1 - 1 / (x + 1)) +
    (1 - 1 / (x + 1)) * (Real.log x + Real.log (2 / 3) - 1 / (x - 1)) -
    Real.log (2 * Real.pi) / 2 - Real.log x / 2 - 1 / (12 * x) +
    2 * (Real.log (2 * Real.pi) / 2 - 1) := by
  unfold R_lb
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hterm : (1 - 1 / (x + 1)) * (1 / (x - 1)) = x / (x ^ 2 - 1) := by
    field_simp [h1, h2, h3]; ring
  rw [← hterm]
  ring

private lemma L2_5_residue_real_bounds {i : ℕ} (hi20 : 20 ≤ i) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    let W : ℝ := (3 * (Sa L : ℝ)) / (E : ℝ)
    2 * (i : ℝ) / 3 < W ∧
    W ≤ (2 * (i : ℝ) + 1) / 3 ∧
    3 * (L : ℝ) / (E : ℝ) ≤ 2 ∧
    2 - 2 / ((i : ℝ) + 1) ≤ 3 * (L : ℝ) / (E : ℝ) ∧
    1 - 1 / ((i : ℝ) + 1) ≤ (i : ℝ) - 9 * (L : ℝ) ^ 2 / (4 * (E : ℝ)) ∧
    Real.log (i : ℝ) + Real.log (2 / 3) - 1 / ((i : ℝ) - 1) ≤ Real.log (L : ℝ) ∧
    (3 / (E : ℝ)) * ((L : ℝ) * ((L : ℝ) + 2) / 2) = W + 3 * (L : ℝ) / (2 * (E : ℝ)) := by
  intro L E W
  have hres := residue_bounds_mod3 (by omega : 4 ≤ i)
  rcases hres with ⟨hE_pos, _, hL1, hW_lo, hW_hi, h3LE_hi, h3LE_lo, h9_lo, h9_sub⟩
  have hE_rpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hi_rpos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have h2S : (2 : ℝ) * (Sa L : ℝ) = (L : ℝ) * ((L : ℝ) + 1) := by
    exact_mod_cast two_mul_Sa L
  have hW_eq : W = 3 * (L : ℝ) * ((L : ℝ) + 1) / (2 * (E : ℝ)) := by
    simp only [W]
    have hE_ne : (E : ℝ) ≠ 0 := ne_of_gt hE_rpos
    rw [div_eq_div_iff hE_ne (by positivity)]
    have : 3 * (Sa L : ℝ) * (2 * (E : ℝ)) = 3 * (2 * (Sa L : ℝ)) * (E : ℝ) := by ring
    rw [this, h2S]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have : ((4 * i * E : ℕ) : ℝ) < ((9 * L * (L + 1) : ℕ) : ℝ) := by exact_mod_cast hW_lo
    push_cast at this; linarith
  · rw [hW_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ((9 * L * (L + 1) : ℕ) : ℝ) ≤ (((4 * i + 2) * E : ℕ) : ℝ) := by exact_mod_cast hW_hi
    push_cast at this; linarith
  · rw [div_le_iff₀ hE_rpos]
    exact_mod_cast h3LE_hi
  · have hcast : ((2 * i * E : ℕ) : ℝ) ≤ ((3 * L * (i + 1) : ℕ) : ℝ) := by exact_mod_cast h3LE_lo
    push_cast at hcast
    have h2eq : (2 : ℝ) - 2 / ((i : ℝ) + 1) = 2 * (i : ℝ) / ((i : ℝ) + 1) := by
      field_simp [ne_of_gt hi1_pos]; ring
    rw [h2eq, div_le_div_iff₀ hi1_pos hE_rpos]
    linarith
  · have hcast : ((4 * E * i : ℕ) : ℝ) ≤ (((4 * E * i - 9 * L * L) * (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast h9_lo
    have hsub_cast : ((4 * E * i - 9 * L * L : ℕ) : ℝ) = 4 * (E : ℝ) * (i : ℝ) - 9 * (L : ℝ) ^ 2 := by
      rw [Nat.cast_sub h9_sub]; push_cast; ring
    push_cast at hcast
    rw [hsub_cast] at hcast
    have h1eq : (1 : ℝ) - 1 / ((i : ℝ) + 1) = (i : ℝ) / ((i : ℝ) + 1) := by
      field_simp [ne_of_gt hi1_pos]; ring
    have h2eq : (i : ℝ) - 9 * (L : ℝ) ^ 2 / (4 * (E : ℝ)) =
        (4 * (E : ℝ) * (i : ℝ) - 9 * (L : ℝ) ^ 2) / (4 * (E : ℝ)) := by
      field_simp [ne_of_gt hE_rpos]
    rw [h1eq, h2eq, div_le_div_iff₀ hi1_pos (by positivity)]
    linarith
  · have hL_frac : (2 / 3 : ℝ) * (i : ℝ) * (1 - 1 / (i : ℝ)) ≤ (L : ℝ) := by
      have h3L : 2 * i - 2 ≤ 3 * L := by dsimp only [L]; omega
      have hcast : ((2 * i - 2 : ℕ) : ℝ) ≤ (3 * (L : ℝ)) := by exact_mod_cast h3L
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * i)] at hcast
      push_cast at hcast
      have : (2 / 3 : ℝ) * (i : ℝ) * (1 - 1 / (i : ℝ)) = (2 * (i : ℝ) - 2) / 3 := by
        field_simp [ne_of_gt hi_rpos]
      linarith
    have h1sub_pos : (0 : ℝ) < 1 - 1 / (i : ℝ) := by
      have : 1 / (i : ℝ) < 1 := (div_lt_one hi_rpos).mpr (by exact_mod_cast (by omega : 1 < i))
      linarith
    have hlog_le := Real.log_le_log (by positivity) hL_frac
    rw [Real.log_mul (by positivity) (ne_of_gt h1sub_pos),
        Real.log_mul (by norm_num) (ne_of_gt hi_rpos)] at hlog_le
    have h1 := log_one_sub_ge_neg_div (x := 1 / (i : ℝ))
      ((div_lt_one hi_rpos).mpr (by exact_mod_cast (by omega : 1 < i)))
    have hdiv_eq : -(1 / (i : ℝ)) / (1 - 1 / (i : ℝ)) = -1 / ((i : ℝ) - 1) :=
      neg_inv_div_one_sub_inv (by exact_mod_cast (by omega : 1 < i))
    rw [hdiv_eq, neg_div] at h1
    linarith
  · rw [hW_eq]; ring

/-- Pure-Mathlib **General `L2.5` Lower Bound** on the symmetric triangle functional `Phi(n, i)`:
For ALL `i ≥ 20` and ALL `n ≥ 2 * i + 2`, if `IsCounterexampleAt (i + 1) n i j`, then
```
((i - 1) / 3) * log (n / i) +
  i * ((1 / 2) * log (1 - (i - 1) / n) + (2 / 3) * (log 4 / 3 - log (3 / 2) - 1 / (i - 1))) +
  R_lb i
< (1 / E) * ∑ p ∈ (range (i + 1)).filter Nat.Prime, psiP p n i j L L E * log p
```
where `L = 2 * i / 3` and `E = 3 * L - (i - 1)`. -/
theorem L2_5_general_phi_lb {n i j : ℕ}
    (hce : IsCounterexampleAt (i + 1) n i j) (hi20 : 20 ≤ i) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    (((i : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (i : ℝ)) +
      (i : ℝ) * ((1 / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) +
        (2 / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1))) +
      R_lb (i : ℝ) <
      (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) := by
  intro L E
  rcases hce with ⟨hi1, hij, hjn, hno⟩
  have hce' : IsCounterexampleAt (i + 1) n i j := ⟨hi1, hij, hjn, hno⟩
  have hres := residue_bounds_mod3 (by omega : 4 ≤ i)
  have hE_pos : 0 < E := hres.1
  have hLi : L < i := hres.2.1
  have hL1 : 1 ≤ L := hres.2.2.1
  have hE_rpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hi_rpos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hn_gt_i : i < n := by omega
  have hmain := L3_1_three_way_coupled_log hce' (by omega) (by omega) hLi hLi (by omega)
  have hE_eq : 2 * L + L - (i - 1) = E := by dsimp only [E]; omega
  rw [hE_eq] at hmain
  set S := Sa L
  have hPn_eq : Pn L L = 3 * S := by unfold Pn Sa Sb; dsimp only [S]; unfold Sa; omega
  rw [hPn_eq] at hmain
  set W : ℝ := (3 * (S : ℝ)) / (E : ℝ)
  obtain ⟨hW_gt, hW_le, h3LE_le2, h3LE_ge, h9_ge, hlogL_ge, hcoeff_logL⟩ :=
    L2_5_residue_real_bounds hi20
  -- Step 1: Divide hmain by E > 0
  have hdiv_main :
      Real.log (Nat.choose n i : ℝ) - W * Real.log (n : ℝ) +
        (W / 3) * Real.log 4 + (3 / (E : ℝ)) * Real.log (superfactorial L : ℝ) <
      (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) := by
    have h := div_lt_div_of_pos_right hmain hE_rpos
    have hL_eq : ((E : ℝ) * Real.log (Nat.choose n i : ℝ) + (S : ℝ) * Real.log 4 +
        2 * Real.log (superfactorial L : ℝ) + Real.log (superfactorial L : ℝ)) / (E : ℝ) =
        Real.log (Nat.choose n i : ℝ) + (W / 3) * Real.log 4 + (3 / (E : ℝ)) * Real.log (superfactorial L : ℝ) := by
      simp only [W]; field_simp [ne_of_gt hE_rpos]; ring
    have hR_eq : ((3 * (S : ℝ)) * Real.log (n : ℝ) +
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, (psiP p n i j L L E : ℝ) * Real.log (p : ℝ)) / (E : ℝ) =
        W * Real.log (n : ℝ) + (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) := by
      simp only [W]; field_simp [ne_of_gt hE_rpos]
    push_cast at h
    rw [hL_eq, hR_eq] at h
    linarith
  -- Step 2: Apply pairing + Robbins + superfactorial lower bounds
  have hpair := log_choose_ge_pairing hi1 hn_gt_i
  have hrob := robbins_log_factorial_le hi1
  have hsup_log : Real.log (superfactorial L : ℝ) = ∑ m ∈ Finset.Icc 1 L, Real.log (m.factorial : ℝ) := by
    unfold superfactorial
    rw [Nat.cast_prod, Real.log_prod]
    intro m _; exact_mod_cast Nat.factorial_ne_zero m
  have hsup := superfactorial_log_ge hL1
  rw [← hsup_log] at hsup
  -- Step 3: Algebraic combination
  have hlog_ni_pos : 0 < Real.log ((n : ℝ) / (i : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hi_rpos]
    exact_mod_cast hn_gt_i
  have hiW_term : (((i : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (i : ℝ)) ≤
      ((i : ℝ) - W) * Real.log ((n : ℝ) / (i : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_ni_pos.le
  have hlin_pos : 0 ≤ Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1) := by
    have hln2_lo := log_2_bounds.1
    have hln4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hln32 : Real.log (3 / 2) = -Real.log (2 / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    have hinv : 1 / ((i : ℝ) - 1) ≤ 1 / 19 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : (20 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi20
      linarith
    linarith [log_two_thirds_bounds.1]
  have hW_lin_term : (2 * (i : ℝ) / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1)) ≤
      W * (Real.log 4 / 3 + (Real.log (L : ℝ) - Real.log (i : ℝ))) := by
    have hln32 : Real.log (2 / 3) = -Real.log (3 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    have hinner : Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1) ≤
        Real.log 4 / 3 + (Real.log (L : ℝ) - Real.log (i : ℝ)) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hW_gt.le hlin_pos
    have h2 := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ W)
    linarith
  have hlogL_lb_nn : 0 ≤ Real.log (i : ℝ) + Real.log (2 / 3) - 1 / ((i : ℝ) - 1) := by
    have hlogi : Real.log 20 ≤ Real.log (i : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hi20)
    have hln20 := log_20_ge
    have hinv : 1 / ((i : ℝ) - 1) ≤ 1 / 19 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : (20 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi20
      linarith
    linarith [log_two_thirds_bounds.1]
  have h3L2E_term : (1 - 1 / ((i : ℝ) + 1)) * (Real.log (i : ℝ) + Real.log (2 / 3) - 1 / ((i : ℝ) - 1)) ≤
      (3 * (L : ℝ) / (2 * (E : ℝ))) * Real.log (L : ℝ) := by
    have hcoeff : 1 - 1 / ((i : ℝ) + 1) ≤ 3 * (L : ℝ) / (2 * (E : ℝ)) := by
      rw [show 3 * (L : ℝ) / (2 * (E : ℝ)) = (3 * (L : ℝ) / (E : ℝ)) / 2 by ring]
      have h2 : (2 : ℝ) / ((i : ℝ) + 1) = 2 * (1 / ((i : ℝ) + 1)) := by ring
      linarith [h3LE_ge, h2]
    have hnn : 0 ≤ 3 * (L : ℝ) / (2 * (E : ℝ)) := by positivity
    exact mul_le_mul hcoeff hlogL_ge hlogL_lb_nn hnn
  have hcneg : Real.log (2 * Real.pi) / 2 - 1 ≤ 0 := by linarith [log_two_pi_bounds.2]
  have h3LE_cneg : 2 * (Real.log (2 * Real.pi) / 2 - 1) ≤
      (3 * (L : ℝ) / (E : ℝ)) * (Real.log (2 * Real.pi) / 2 - 1) := by
    nlinarith [h3LE_le2, hcneg]
  have hlog2pii : Real.log (2 * Real.pi * (i : ℝ)) = Real.log (2 * Real.pi) + Real.log (i : ℝ) :=
    Real.log_mul (by positivity) (ne_of_gt hi_rpos)
  have hlog_ni_eq : Real.log ((n : ℝ) / (i : ℝ)) = Real.log (n : ℝ) - Real.log (i : ℝ) :=
    Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (ne_of_gt hi_rpos)
  have hR_id := R_lb_eq_expanded (x := (i : ℝ)) (by exact_mod_cast (by omega : 1 < i))
  have hsup_mul := mul_le_mul_of_nonneg_left hsup (show (0 : ℝ) ≤ 3 / (E : ℝ) by positivity)
  have hsup_expand :
      (3 / (E : ℝ)) * ((L : ℝ) * ((L : ℝ) + 2) / 2 * Real.log (L : ℝ) - 3 / 4 * (L : ℝ) ^ 2 +
        (Real.log (2 * Real.pi) / 2 - 1) * (L : ℝ) + 1 / 4) =
      W * Real.log (L : ℝ) + (3 * (L : ℝ) / (2 * (E : ℝ))) * Real.log (L : ℝ) -
      9 * (L : ℝ) ^ 2 / (4 * (E : ℝ)) +
      (3 * (L : ℝ) / (E : ℝ)) * (Real.log (2 * Real.pi) / 2 - 1) +
      3 / (4 * (E : ℝ)) := by
    rw [mul_add, mul_add, mul_sub, ← mul_assoc, hcoeff_logL]
    ring
  have h34E_pos : (0 : ℝ) < 3 / (4 * (E : ℝ)) := by positivity
  rw [hR_id]
  rw [hlog2pii] at hrob
  rw [hlog_ni_eq] at hiW_term ⊢
  linarith

/-- Standard Kummer upper bound on `psiP`: `psiP p n i j La Lb E ≤ E * Nat.log p n` for any prime `p`. -/
lemma psiP_le_E_mul_log {p n i j La Lb E : ℕ} (hp : p.Prime) (hn : 0 < n) :
    psiP p n i j La Lb E ≤ (E : ℤ) * (Nat.log p n : ℤ) := by
  unfold psiP
  have hpow : p ^ (Nat.choose n i).factorization p ≤ n := Nat.pow_factorization_choose_le hn
  have hle : (Nat.choose n i).factorization p ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpow
  have hle_z : ((Nat.choose n i).factorization p : ℤ) ≤ (Nat.log p n : ℤ) := by exact_mod_cast hle
  have hmul : (E : ℤ) * ((Nat.choose n i).factorization p : ℤ) ≤ (E : ℤ) * (Nat.log p n : ℤ) :=
    mul_le_mul_of_nonneg_left hle_z (Int.natCast_nonneg E)
  linarith [Int.natCast_nonneg ((triR n i j La Lb).factorization p)]

/-! ## Section: T3_FiniteRangeClosure.lean -/

/-!
# T3: Unconditional Pure-Kernel Finite-Range Closure (Track 2A)

100% pure stock-Mathlib (zero external PNT hypotheses, pure-kernel verification).
Closes:
- **Weak `erdos_699` (`p ≥ i`):** `i = 29` and ALL `35 ≤ i ≤ 1799`.
- **Strict `erdos_szekeres_strengthening` (`p > i`):** ALL `44 ≤ i ≤ 1799` plus `{35, 36, 38, 39, 40, 41, 42}`.
-/

/-! ## Part 1: Pure-Kernel `floorLogP`, Exact `ℤ` Floor/Ceil Division, Binary Checker, and Prime Table `≤ 1799` -/

/-- Exact floor division `⌊a / b⌋` in `ℤ` for `b > 0` (`Int.ediv` in Lean 4). -/
def divFloorZ (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

/-- Exact ceiling division `⌈a / b⌉` in `ℤ` for `b > 0`. -/
def divCeilZ (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

lemma divFloorZ_le {a : ℤ} {b : ℕ} (hb : 0 < b) :
    (divFloorZ a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r]
  have h : divFloorZ a b * (b : ℤ) ≤ a := by
    unfold divFloorZ
    have hb_z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    have hmod := Int.emod_nonneg a (ne_of_gt hb_z)
    have hdiv := Int.mul_ediv_add_emod a (b : ℤ)
    linarith
  exact_mod_cast h

lemma le_divCeilZ {a : ℤ} {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeilZ a b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r]
  have h : a ≤ divCeilZ a b * (b : ℤ) := by
    unfold divCeilZ
    have hb_z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    have hmod := Int.emod_nonneg (-a) (ne_of_gt hb_z)
    have hdiv := Int.mul_ediv_add_emod (-a) (b : ℤ)
    linarith
  exact_mod_cast h

/-- Structural-recursion `⌊log_p n⌋` with fuel `80` (exact for all `2 ≤ p`, `1 ≤ n < 2^81`). -/
def floorLogPFuel (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, k, _ => k
  | f + 1, n, k, pw => if pw * p ≤ n then floorLogPFuel p f n (k + 1) (pw * p) else k

def floorLogP (n p : ℕ) : ℕ := floorLogPFuel p 80 n 0 1

private lemma floorLogPFuel_spec (p : ℕ) :
    ∀ (f n k pw : ℕ), pw = p ^ k → pw ≤ n → n < p ^ (k + f + 1) →
      let r := floorLogPFuel p f n k pw
      p ^ r ≤ n ∧ n < p ^ (r + 1) := by
  intro f
  induction f with
  | zero =>
    intro n k pw hpw hle hlt
    dsimp only [floorLogPFuel]
    rw [hpw] at hle
    exact ⟨hle, by simpa using hlt⟩
  | succ f ih =>
    intro n k pw hpw hle hlt
    dsimp only [floorLogPFuel]
    split_ifs with h
    · have hpw' : pw * p = p ^ (k + 1) := by rw [hpw, pow_succ]
      have hlt' : n < p ^ ((k + 1) + f + 1) := by
        have : (k + 1) + f + 1 = k + (f + 1) + 1 := by omega
        rwa [this]
      exact ih n (k + 1) (pw * p) hpw' h hlt'
    · rw [hpw] at hle h
      refine ⟨hle, ?_⟩
      rw [pow_succ]
      omega

lemma floorLogP_eq_natLog {n p : ℕ} (hp : 1 < p) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 81) :
    floorLogP n p = Nat.log p n := by
  have hpow : 2 ^ 81 ≤ p ^ 81 := Nat.pow_le_pow_left (by omega) 81
  have hlt : n < p ^ (0 + 80 + 1) := by
    have : 0 + 80 + 1 = 81 := rfl
    rw [this]; omega
  have hspec := floorLogPFuel_spec p 80 n 0 1 rfl hn1 hlt
  symm
  exact (Nat.log_eq_iff (Or.inr ⟨hp, by omega⟩)).mpr hspec

/-- Balanced binary-tree range predicate checker (`depth = O(log len)` — zero `maxRecDepth`!). -/
private def checkBinAux (pred : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len == 0 then true else pred lo
  | fuel + 1, lo, len =>
      if len == 0 then true
      else if len == 1 then pred lo
      else
        let h := len / 2
        checkBinAux pred fuel lo h && checkBinAux pred fuel (lo + h) (len - h)

private lemma checkBinAux_sound (pred : ℕ → Bool) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel → checkBinAux pred fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → pred x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen hchk x h1 h2
    unfold checkBinAux at hchk
    have hlen1 : len = 1 := by simp at hlen; omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa using hchk
  | succ fuel ih =>
    intro lo len hlen hchk x h1 h2
    unfold checkBinAux at hchk
    split_ifs at hchk with h0 h1'
    · simp only [beq_iff_eq] at h0; omega
    · simp only [beq_iff_eq] at h1'; subst h1'
      have hx : x = lo := by omega
      subst hx; exact hchk
    · simp only [Bool.and_eq_true] at hchk
      set h := len / 2
      have hlen_gt : 2 ≤ len := by
        simp only [beq_iff_eq] at h0 h1'; omega
      have hh1 : h ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hh2 : len - h ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      by_cases hxh : x < lo + h
      · exact ih lo h hh1 hchk.1 x h1 hxh
      · exact ih (lo + h) (len - h) hh2 hchk.2 x (by omega) (by omega)

/-- All 13 primes `≤ 41` (covering `√d` for all `d < 1800 < 43^2 = 1849`). -/
private def sp43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private lemma sp43_pw : sp43.Pairwise (· ≤ ·) := by decide
private lemma sp43_all_ge2 : sp43.all (fun q => decide (2 ≤ q)) = true := by decide

private lemma mem_sp43_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 41) : q ∈ sp43 := by
  have hmem := mem_smallPrimes653_of_prime hq (by omega)
  have hsub : ∀ x ∈ smallPrimes653, x ≤ 41 → x ∈ sp43 := by decide
  exact hsub q hmem hle

private def isPrime1800 (d : ℕ) : Bool :=
  2 ≤ d && d < 1800 && checkNoSmallDiv d sp43

private lemma checkNoSmallDiv_iff (p : ℕ) :
    ∀ (qs : List ℕ), qs.Pairwise (· ≤ ·) → qs.all (fun q => decide (2 ≤ q)) = true →
      (checkNoSmallDiv p qs = true ↔ ∀ q ∈ qs, q * q ≤ p → p % q ≠ 0) := by
  intro qs
  induction qs with
  | nil => intro _ _; simp [checkNoSmallDiv]
  | cons a qs ih =>
    intro hpw hall
    rw [List.pairwise_cons] at hpw
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    unfold checkNoSmallDiv
    split_ifs with hlt hmod
    · constructor
      · intro _ q hq hsq
        rcases List.mem_cons.mp hq with rfl | hmem
        · omega
        · have : a * a ≤ q * q := Nat.mul_le_mul (hpw.1 q hmem) (hpw.1 q hmem)
          omega
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h
        have hsq : a * a ≤ p := by omega
        exact absurd (beq_iff_eq.mp hmod) (h a List.mem_cons_self hsq)
    · rw [ih hpw.2 hall.2]
      constructor
      · intro h q hq hsq
        rcases List.mem_cons.mp hq with rfl | hmem
        · intro h0; exact hmod (beq_iff_eq.mpr h0)
        · exact h q hmem hsq
      · intro h q hq hsq
        exact h q (List.mem_cons_of_mem a hq) hsq

private lemma isPrime1800_iff {d : ℕ} (hd : d < 1800) : isPrime1800 d = true ↔ d.Prime := by
  unfold isPrime1800
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hd2, _⟩, hchk⟩
    rw [checkNoSmallDiv_iff d sp43 sp43_pw sp43_all_ge2] at hchk
    by_contra hnp
    have hmf_p : d.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : d.minFac * d.minFac ≤ d := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < d) hnp
    have hmf_le : d.minFac ≤ 41 := by
      by_contra hgt
      have hne42 : d.minFac ≠ 42 := by
        intro heq; rw [heq] at hmf_p; exact absurd hmf_p (by decide)
      have hge43 : 43 ≤ d.minFac := by omega
      have : 43 * 43 ≤ d.minFac * d.minFac := Nat.mul_le_mul hge43 hge43
      omega
    exact hchk d.minFac (mem_sp43_of_prime hmf_p hmf_le) hmf_sq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd d))
  · intro hp
    refine ⟨⟨hp.two_le, hd⟩, ?_⟩
    rw [checkNoSmallDiv_iff d sp43 sp43_pw sp43_all_ge2]
    intro q hq hsq hmod
    have hall := List.all_eq_true.mp sp43_all_ge2
    have hq2 : 2 ≤ q := of_decide_eq_true (hall q hq)
    have hqdvd : q ∣ d := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hqdvd with rfl | rfl
    · omega
    · nlinarith

/-- Simultaneously checks primality, strict ordering, completeness on `[lo, lo + count)`,
and exact `SCALE = 10^9` `lnBounds` brackets for a chunk of `(p, lo_p, hi_p)` entries. -/
private def checkPrimeLogRange : ℕ → ℕ → List (ℕ × ℤ × ℤ) → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | d, n + 1, [] => if !isPrime1800 d then checkPrimeLogRange (d + 1) n [] else false
  | d, n + 1, (p, lo, hi) :: rest =>
      if d == p then
        isPrime1800 p && decide (lo ≤ (lnBounds p).1 ∧ (lnBounds p).2 ≤ hi) &&
        checkPrimeLogRange (d + 1) n rest
      else if !isPrime1800 d then
        checkPrimeLogRange (d + 1) n ((p, lo, hi) :: rest)
      else false

private def RangeValid (lo hi : ℕ) (xs : List (ℕ × ℤ × ℤ)) : Prop :=
  lo ≤ hi ∧
  (∀ e ∈ xs, lo ≤ e.1 ∧ e.1 < hi ∧ e.1.Prime ∧
    (e.2.1 : ℝ) / (SCALE : ℝ) ≤ Real.log (e.1 : ℝ) ∧
    Real.log (e.1 : ℝ) ≤ (e.2.2 : ℝ) / (SCALE : ℝ)) ∧
  (xs.map Prod.fst).Pairwise (· < ·) ∧
  (∀ p, lo ≤ p → p < hi → p.Prime → ∃ e ∈ xs, e.1 = p)

private lemma checkPrimeLogRange_sound :
    ∀ (n lo : ℕ) (xs : List (ℕ × ℤ × ℤ)),
      lo + n ≤ 1800 →
      checkPrimeLogRange lo n xs = true →
      RangeValid lo (lo + n) xs := by
  intro n
  induction n with
  | zero =>
    intro lo xs _ hchk
    cases xs with
    | nil =>
      refine ⟨by omega, by simp, List.Pairwise.nil, fun p h1 h2 _ => by omega⟩
    | cons _ _ => simp [checkPrimeLogRange] at hchk
  | succ n ih =>
    intro lo xs hbound hchk
    cases xs with
    | nil =>
      unfold checkPrimeLogRange at hchk
      split_ifs at hchk with hnp
      obtain ⟨_, _, _, hcomp⟩ := ih (lo + 1) [] (by omega) hchk
      refine ⟨by omega, by simp, List.Pairwise.nil, fun p h1 h2 hp => ?_⟩
      by_cases hpeq : p = lo
      · subst hpeq
        have htrue : isPrime1800 p = true := (isPrime1800_iff (by omega)).mpr hp
        simp [htrue] at hnp
      · exact hcomp p (by omega) (by omega) hp
    | cons head rest =>
      rcases head with ⟨p0, lo0, hi0⟩
      unfold checkPrimeLogRange at hchk
      split_ifs at hchk with heq hnp
      · simp only [beq_iff_eq] at heq
        subst p0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hp0_b, ⟨hlo0, hhi0⟩⟩, hrest⟩
        have hp0 : lo.Prime := (isPrime1800_iff (by omega)).mp hp0_b
        have hln_lo : (lo0 : ℝ) / (SCALE : ℝ) ≤ Real.log (lo : ℝ) :=
          log_ge_of_lnBounds hp0.one_lt.le (lt_trans (by omega : lo < 1800) (by decide)) hlo0
        have hln_hi : Real.log (lo : ℝ) ≤ (hi0 : ℝ) / (SCALE : ℝ) :=
          log_le_of_lnBounds hp0.one_lt.le (lt_trans (by omega : lo < 1800) (by decide)) hhi0
        obtain ⟨_, hval, hpw, hcomp⟩ := ih (lo + 1) rest (by omega) hrest
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨le_rfl, by omega, hp0, hln_lo, hln_hi⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hval e hmem
            exact ⟨by omega, by omega, h3, h4, h5⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, hpw⟩
          rw [List.mem_map] at hq
          rcases hq with ⟨e, he, rfl⟩
          have := (hval e he).1; omega
        · intro p h1 h2 hp
          by_cases hpeq : p = lo
          · exact ⟨(lo, lo0, hi0), List.mem_cons_self, hpeq.symm⟩
          · obtain ⟨e, he, rfl⟩ := hcomp p (by omega) (by omega) hp
            exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      · obtain ⟨_, hval, hpw, hcomp⟩ := ih (lo + 1) ((p0, lo0, hi0) :: rest) (by omega) hchk
        refine ⟨by omega, ?_, hpw, ?_⟩
        · intro e he
          obtain ⟨h1, h2, h3, h4, h5⟩ := hval e he
          exact ⟨by omega, by omega, h3, h4, h5⟩
        · intro p h1 h2 hp
          by_cases hpeq : p = lo
          · subst hpeq
            have htrue : isPrime1800 p = true := (isPrime1800_iff (by omega)).mpr hp
            simp [htrue] at hnp
          · exact hcomp p (by omega) (by omega) hp

private def pltR_0 : List (ℕ × ℤ × ℤ) := [(2, (693147165 : ℤ), (693147195 : ℤ)), (3, (1098612253 : ℤ), (1098612321 : ℤ)), (5, (1609437879 : ℤ), (1609437947 : ℤ)), (7, (1945910097 : ℤ), (1945910195 : ℤ)), (11, (2397895207 : ℤ), (2397895335 : ℤ)), (13, (2564949290 : ℤ), (2564949418 : ℤ)), (17, (2833213280 : ℤ), (2833213408 : ℤ)), (19, (2944438915 : ℤ), (2944439043 : ℤ)), (23, (3135494134 : ℤ), (3135494292 : ℤ)), (29, (3367295746 : ℤ), (3367295904 : ℤ)), (31, (3433987120 : ℤ), (3433987278 : ℤ)), (37, (3610917833 : ℤ), (3610917991 : ℤ)), (41, (3713571986 : ℤ), (3713572144 : ℤ)), (43, (3761200016 : ℤ), (3761200204 : ℤ)), (47, (3850147503 : ℤ), (3850147691 : ℤ)), (53, (3970291814 : ℤ), (3970292002 : ℤ))]
private lemma pltR_0_ok : checkPrimeLogRange 2 56 pltR_0 = true := by decide
private def pltR_1 : List (ℕ × ℤ × ℤ) := [(59, (4077537344 : ℤ), (4077537532 : ℤ)), (61, (4110873763 : ℤ), (4110873951 : ℤ)), (67, (4204692524 : ℤ), (4204692712 : ℤ)), (71, (4262679781 : ℤ), (4262679969 : ℤ)), (73, (4290459346 : ℤ), (4290459534 : ℤ)), (79, (4369447756 : ℤ), (4369447944 : ℤ)), (83, (4418840513 : ℤ), (4418840701 : ℤ)), (89, (4488636256 : ℤ), (4488636474 : ℤ)), (97, (4574710865 : ℤ), (4574711083 : ℤ)), (101, (4615120403 : ℤ), (4615120621 : ℤ)), (103, (4634728874 : ℤ), (4634729092 : ℤ)), (107, (4672828719 : ℤ), (4672828937 : ℤ)), (109, (4691347767 : ℤ), (4691347985 : ℤ)), (113, (4727387704 : ℤ), (4727387922 : ℤ))]
private lemma pltR_1_ok : checkPrimeLogRange 58 56 pltR_1 = true := by decide
private def pltR_2 : List (ℕ × ℤ × ℤ) := [(127, (4844186970 : ℤ), (4844187188 : ℤ)), (131, (4875197214 : ℤ), (4875197432 : ℤ)), (137, (4919980816 : ℤ), (4919981034 : ℤ)), (139, (4934473822 : ℤ), (4934474040 : ℤ)), (149, (5003946195 : ℤ), (5003946413 : ℤ)), (151, (5017279725 : ℤ), (5017279943 : ℤ)), (157, (5056245694 : ℤ), (5056245912 : ℤ)), (163, (5093750090 : ℤ), (5093750308 : ℤ)), (167, (5117993700 : ℤ), (5117993918 : ℤ))]
private lemma pltR_2_ok : checkPrimeLogRange 114 56 pltR_2 = true := by decide
private def pltR_3 : List (ℕ × ℤ × ℤ) := [(173, (5153291465 : ℤ), (5153291713 : ℤ)), (179, (5187385677 : ℤ), (5187385925 : ℤ)), (181, (5198496902 : ℤ), (5198497150 : ℤ)), (191, (5252273299 : ℤ), (5252273547 : ℤ)), (193, (5262690059 : ℤ), (5262690307 : ℤ)), (197, (5283203599 : ℤ), (5283203847 : ℤ)), (199, (5293304695 : ℤ), (5293304943 : ℤ)), (211, (5351858002 : ℤ), (5351858250 : ℤ)), (223, (5407171641 : ℤ), (5407171889 : ℤ))]
private lemma pltR_3_ok : checkPrimeLogRange 170 56 pltR_3 = true := by decide
private def pltR_4 : List (ℕ × ℤ × ℤ) := [(227, (5424949887 : ℤ), (5424950135 : ℤ)), (229, (5433721873 : ℤ), (5433722121 : ℤ)), (233, (5451038322 : ℤ), (5451038570 : ℤ)), (239, (5476463421 : ℤ), (5476463669 : ℤ)), (241, (5484796802 : ℤ), (5484797050 : ℤ)), (251, (5525452808 : ℤ), (5525453056 : ℤ)), (257, (5549075959 : ℤ), (5549076207 : ℤ)), (263, (5572153906 : ℤ), (5572154154 : ℤ)), (269, (5594711253 : ℤ), (5594711501 : ℤ)), (271, (5602118695 : ℤ), (5602118943 : ℤ)), (277, (5624017380 : ℤ), (5624017628 : ℤ)), (281, (5638354543 : ℤ), (5638354791 : ℤ))]
private lemma pltR_4_ok : checkPrimeLogRange 226 56 pltR_4 = true := by decide
private def pltR_5 : List (ℕ × ℤ × ℤ) := [(283, (5645446772 : ℤ), (5645447020 : ℤ)), (293, (5680172483 : ℤ), (5680172731 : ℤ)), (307, (5726847621 : ℤ), (5726847869 : ℤ)), (311, (5739792786 : ℤ), (5739793034 : ℤ)), (313, (5746203063 : ℤ), (5746203311 : ℤ)), (317, (5758901648 : ℤ), (5758901896 : ℤ)), (331, (5802118248 : ℤ), (5802118496 : ℤ)), (337, (5820082803 : ℤ), (5820083051 : ℤ))]
private lemma pltR_5_ok : checkPrimeLogRange 282 56 pltR_5 = true := by decide
private def pltR_6 : List (ℕ × ℤ × ℤ) := [(347, (5849324635 : ℤ), (5849324913 : ℤ)), (349, (5855071777 : ℤ), (5855072055 : ℤ)), (353, (5866467912 : ℤ), (5866468190 : ℤ)), (359, (5883322243 : ℤ), (5883322521 : ℤ)), (367, (5905361702 : ℤ), (5905361980 : ℤ)), (373, (5921578275 : ℤ), (5921578553 : ℤ)), (379, (5937536059 : ℤ), (5937536337 : ℤ)), (383, (5948034844 : ℤ), (5948035122 : ℤ)), (389, (5963579198 : ℤ), (5963579476 : ℤ))]
private lemma pltR_6_ok : checkPrimeLogRange 338 56 pltR_6 = true := by decide
private def pltR_7 : List (ℕ × ℤ × ℤ) := [(397, (5983936135 : ℤ), (5983936413 : ℤ)), (401, (5993961282 : ℤ), (5993961560 : ℤ)), (409, (6013715011 : ℤ), (6013715289 : ℤ)), (419, (6037870774 : ℤ), (6037871052 : ℤ)), (421, (6042632689 : ℤ), (6042632967 : ℤ)), (431, (6066107945 : ℤ), (6066108223 : ℤ)), (433, (6070737581 : ℤ), (6070737859 : ℤ)), (439, (6084499267 : ℤ), (6084499545 : ℤ)), (443, (6093569625 : ℤ), (6093569903 : ℤ)), (449, (6107022742 : ℤ), (6107023020 : ℤ))]
private lemma pltR_7_ok : checkPrimeLogRange 394 56 pltR_7 = true := by decide
private def pltR_8 : List (ℕ × ℤ × ℤ) := [(457, (6124683245 : ℤ), (6124683523 : ℤ)), (461, (6133397896 : ℤ), (6133398174 : ℤ)), (463, (6137726908 : ℤ), (6137727186 : ℤ)), (467, (6146329111 : ℤ), (6146329389 : ℤ)), (479, (6171700451 : ℤ), (6171700729 : ℤ)), (487, (6188263977 : ℤ), (6188264255 : ℤ)), (491, (6196443982 : ℤ), (6196444260 : ℤ)), (499, (6212605949 : ℤ), (6212606227 : ℤ)), (503, (6220590023 : ℤ), (6220590301 : ℤ))]
private lemma pltR_8_ok : checkPrimeLogRange 450 56 pltR_8 = true := by decide
private def pltR_9 : List (ℕ × ℤ × ℤ) := [(509, (6232447870 : ℤ), (6232448148 : ℤ)), (521, (6255749900 : ℤ), (6255750178 : ℤ)), (523, (6259581323 : ℤ), (6259581601 : ℤ)), (541, (6293419137 : ℤ), (6293419415 : ℤ)), (547, (6304448661 : ℤ), (6304448939 : ℤ)), (557, (6322565098 : ℤ), (6322565376 : ℤ))]
private lemma pltR_9_ok : checkPrimeLogRange 506 56 pltR_9 = true := by decide
private def pltR_10 : List (ℕ × ℤ × ℤ) := [(563, (6333279486 : ℤ), (6333279764 : ℤ)), (569, (6343880293 : ℤ), (6343880571 : ℤ)), (571, (6347389068 : ℤ), (6347389346 : ℤ)), (577, (6357842124 : ℤ), (6357842402 : ℤ)), (587, (6375024678 : ℤ), (6375024956 : ℤ)), (593, (6385194257 : ℤ), (6385194535 : ℤ)), (599, (6395261456 : ℤ), (6395261734 : ℤ)), (601, (6398594792 : ℤ), (6398595070 : ℤ)), (607, (6408528650 : ℤ), (6408528928 : ℤ)), (613, (6418364793 : ℤ), (6418365071 : ℤ)), (617, (6424868882 : ℤ), (6424869160 : ℤ))]
private lemma pltR_10_ok : checkPrimeLogRange 562 56 pltR_10 = true := by decide
private def pltR_11 : List (ℕ × ℤ × ℤ) := [(619, (6428105130 : ℤ), (6428105408 : ℤ)), (631, (6447305720 : ℤ), (6447305998 : ℤ)), (641, (6463029314 : ℤ), (6463029592 : ℤ)), (643, (6466144580 : ℤ), (6466144858 : ℤ)), (647, (6472346152 : ℤ), (6472346430 : ℤ)), (653, (6481576986 : ℤ), (6481577264 : ℤ)), (659, (6490723391 : ℤ), (6490723669 : ℤ)), (661, (6493753697 : ℤ), (6493753975 : ℤ)), (673, (6511745187 : ℤ), (6511745465 : ℤ))]
private lemma pltR_11_ok : checkPrimeLogRange 618 56 pltR_11 = true := by decide
private def pltR_12 : List (ℕ × ℤ × ℤ) := [(677, (6517671130 : ℤ), (6517671408 : ℤ)), (683, (6526494700 : ℤ), (6526495008 : ℤ)), (691, (6538139664 : ℤ), (6538139972 : ℤ)), (701, (6552507728 : ℤ), (6552508036 : ℤ)), (709, (6563855366 : ℤ), (6563855674 : ℤ)), (719, (6577861197 : ℤ), (6577861505 : ℤ)), (727, (6588926317 : ℤ), (6588926625 : ℤ))]
private lemma pltR_12_ok : checkPrimeLogRange 674 56 pltR_12 = true := by decide
private def pltR_13 : List (ℕ × ℤ × ℤ) := [(733, (6597145542 : ℤ), (6597145850 : ℤ)), (739, (6605297760 : ℤ), (6605298068 : ℤ)), (743, (6610695884 : ℤ), (6610696192 : ℤ)), (751, (6621405492 : ℤ), (6621405800 : ℤ)), (757, (6629363092 : ℤ), (6629363400 : ℤ)), (761, (6634633197 : ℤ), (6634633505 : ℤ)), (769, (6645090808 : ℤ), (6645091116 : ℤ)), (773, (6650278887 : ℤ), (6650279195 : ℤ))]
private lemma pltR_13_ok : checkPrimeLogRange 730 56 pltR_13 = true := by decide
private def pltR_14 : List (ℕ × ℤ × ℤ) := [(787, (6668228088 : ℤ), (6668228396 : ℤ)), (797, (6680854518 : ℤ), (6680854826 : ℤ)), (809, (6695798757 : ℤ), (6695799065 : ℤ)), (811, (6698267893 : ℤ), (6698268201 : ℤ)), (821, (6710522949 : ℤ), (6710523257 : ℤ)), (823, (6712956040 : ℤ), (6712956348 : ℤ)), (827, (6717804533 : ℤ), (6717804841 : ℤ)), (829, (6720219995 : ℤ), (6720220303 : ℤ)), (839, (6732210545 : ℤ), (6732210853 : ℤ))]
private lemma pltR_14_ok : checkPrimeLogRange 786 56 pltR_14 = true := by decide
private def pltR_15 : List (ℕ × ℤ × ℤ) := [(853, (6748759386 : ℤ), (6748759694 : ℤ)), (857, (6753437757 : ℤ), (6753438065 : ℤ)), (859, (6755768760 : ℤ), (6755769068 : ℤ)), (863, (6760414529 : ℤ), (6760414837 : ℤ)), (877, (6776506831 : ℤ), (6776507139 : ℤ)), (881, (6781057465 : ℤ), (6781057773 : ℤ)), (883, (6783325039 : ℤ), (6783325347 : ℤ)), (887, (6787844821 : ℤ), (6787845129 : ℤ))]
private lemma pltR_15_ok : checkPrimeLogRange 842 56 pltR_15 = true := by decide
private def pltR_16 : List (ℕ × ℤ × ℤ) := [(907, (6810142289 : ℤ), (6810142597 : ℤ)), (911, (6814542736 : ℤ), (6814543044 : ℤ)), (919, (6823285960 : ℤ), (6823286268 : ℤ)), (929, (6834108577 : ℤ), (6834108885 : ℤ)), (937, (6842683121 : ℤ), (6842683429 : ℤ)), (941, (6846942978 : ℤ), (6846943286 : ℤ)), (947, (6853298931 : ℤ), (6853299239 : ℤ)), (953, (6859614742 : ℤ), (6859615050 : ℤ))]
private lemma pltR_16_ok : checkPrimeLogRange 898 56 pltR_16 = true := by decide
private def pltR_17 : List (ℕ × ℤ × ℤ) := [(967, (6874198334 : ℤ), (6874198642 : ℤ)), (971, (6878326306 : ℤ), (6878326614 : ℤ)), (977, (6884486491 : ℤ), (6884486799 : ℤ)), (983, (6890608958 : ℤ), (6890609266 : ℤ)), (991, (6898714372 : ℤ), (6898714680 : ℤ)), (997, (6904750608 : ℤ), (6904750916 : ℤ)), (1009, (6916714858 : ℤ), (6916715166 : ℤ))]
private lemma pltR_17_ok : checkPrimeLogRange 954 56 pltR_17 = true := by decide
private def pltR_18 : List (ℕ × ℤ × ℤ) := [(1013, (6920671342 : ℤ), (6920671650 : ℤ)), (1019, (6926576871 : ℤ), (6926577179 : ℤ)), (1021, (6928537655 : ℤ), (6928537963 : ℤ)), (1031, (6938284328 : ℤ), (6938284636 : ℤ)), (1033, (6940222312 : ℤ), (6940222620 : ℤ)), (1039, (6946013835 : ℤ), (6946014143 : ℤ)), (1049, (6955592452 : ℤ), (6955592760 : ℤ)), (1051, (6957497214 : ℤ), (6957497522 : ℤ)), (1061, (6966966981 : ℤ), (6966967289 : ℤ)), (1063, (6968850221 : ℤ), (6968850529 : ℤ))]
private lemma pltR_18_ok : checkPrimeLogRange 1010 56 pltR_18 = true := by decide
private def pltR_19 : List (ℕ × ℤ × ℤ) := [(1069, (6974478753 : ℤ), (6974479061 : ℤ)), (1087, (6991176730 : ℤ), (6991177038 : ℤ)), (1091, (6994849828 : ℤ), (6994850136 : ℤ)), (1093, (6996681331 : ℤ), (6996681639 : ℤ)), (1097, (7000334303 : ℤ), (7000334611 : ℤ)), (1103, (7005788862 : ℤ), (7005789170 : ℤ)), (1109, (7011213831 : ℤ), (7011214139 : ℤ)), (1117, (7018401641 : ℤ), (7018401949 : ℤ))]
private lemma pltR_19_ok : checkPrimeLogRange 1066 56 pltR_19 = true := by decide
private def pltR_20 : List (ℕ × ℤ × ℤ) := [(1123, (7023758797 : ℤ), (7023759105 : ℤ)), (1129, (7029087407 : ℤ), (7029087715 : ℤ)), (1151, (7048386251 : ℤ), (7048386559 : ℤ)), (1153, (7050122363 : ℤ), (7050122671 : ℤ)), (1163, (7058757995 : ℤ), (7058758303 : ℤ)), (1171, (7065613205 : ℤ), (7065613513 : ℤ))]
private lemma pltR_20_ok : checkPrimeLogRange 1122 56 pltR_20 = true := by decide
private def pltR_21 : List (ℕ × ℤ × ℤ) := [(1181, (7074116659 : ℤ), (7074116967 : ℤ)), (1187, (7079184238 : ℤ), (7079184546 : ℤ)), (1193, (7084226264 : ℤ), (7084226572 : ℤ)), (1201, (7090909664 : ℤ), (7090909972 : ℤ)), (1213, (7100851751 : ℤ), (7100852059 : ℤ)), (1217, (7104143936 : ℤ), (7104144244 : ℤ)), (1223, (7109061978 : ℤ), (7109062286 : ℤ)), (1229, (7113955951 : ℤ), (7113956259 : ℤ)), (1231, (7115581968 : ℤ), (7115582276 : ℤ))]
private lemma pltR_21_ok : checkPrimeLogRange 1178 56 pltR_21 = true := by decide
private def pltR_22 : List (ℕ × ℤ × ℤ) := [(1237, (7120444213 : ℤ), (7120444521 : ℤ)), (1249, (7130098352 : ℤ), (7130098660 : ℤ)), (1259, (7138072875 : ℤ), (7138073183 : ℤ)), (1277, (7152268698 : ℤ), (7152269006 : ℤ)), (1279, (7153833644 : ℤ), (7153833952 : ℤ)), (1283, (7156956206 : ℤ), (7156956514 : ℤ)), (1289, (7161621845 : ℤ), (7161622153 : ℤ))]
private lemma pltR_22_ok : checkPrimeLogRange 1234 56 pltR_22 = true := by decide
private def pltR_23 : List (ℕ × ℤ × ℤ) := [(1291, (7163172233 : ℤ), (7163172541 : ℤ)), (1297, (7167809025 : ℤ), (7167809333 : ℤ)), (1301, (7170888320 : ℤ), (7170888628 : ℤ)), (1303, (7172424419 : ℤ), (7172424727 : ℤ)), (1307, (7175489556 : ℤ), (7175489864 : ℤ)), (1319, (7184628994 : ℤ), (7184629302 : ℤ)), (1321, (7186144147 : ℤ), (7186144455 : ℤ)), (1327, (7190675876 : ℤ), (7190676184 : ℤ))]
private lemma pltR_23_ok : checkPrimeLogRange 1290 56 pltR_23 = true := by decide
private def pltR_24 : List (ℕ × ℤ × ℤ) := [(1361, (7215974844 : ℤ), (7215975152 : ℤ)), (1367, (7220373662 : ℤ), (7220374000 : ℤ)), (1373, (7224753230 : ℤ), (7224753568 : ℤ)), (1381, (7230562978 : ℤ), (7230563316 : ℤ)), (1399, (7243512799 : ℤ), (7243513137 : ℤ))]
private lemma pltR_24_ok : checkPrimeLogRange 1346 56 pltR_24 = true := by decide
private def pltR_25 : List (ℕ × ℤ × ℤ) := [(1409, (7250635336 : ℤ), (7250635674 : ℤ)), (1423, (7260522422 : ℤ), (7260522760 : ℤ)), (1427, (7263329442 : ℤ), (7263329780 : ℤ)), (1429, (7264730001 : ℤ), (7264730339 : ℤ)), (1433, (7267525252 : ℤ), (7267525590 : ℤ)), (1439, (7271703530 : ℤ), (7271703868 : ℤ)), (1447, (7277247550 : ℤ), (7277247888 : ℤ)), (1451, (7280008077 : ℤ), (7280008415 : ℤ)), (1453, (7281385487 : ℤ), (7281385825 : ℤ))]
private lemma pltR_25_ok : checkPrimeLogRange 1402 56 pltR_25 = true := by decide
private def pltR_26 : List (ℕ × ℤ × ℤ) := [(1459, (7285506373 : ℤ), (7285506711 : ℤ)), (1471, (7293697543 : ℤ), (7293697881 : ℤ)), (1481, (7300472639 : ℤ), (7300472977 : ℤ)), (1483, (7301822166 : ℤ), (7301822504 : ℤ)), (1487, (7304515770 : ℤ), (7304516108 : ℤ)), (1489, (7305859857 : ℤ), (7305860195 : ℤ)), (1493, (7308542622 : ℤ), (7308542960 : ℤ)), (1499, (7312553321 : ℤ), (7312553659 : ℤ)), (1511, (7320526785 : ℤ), (7320527123 : ℤ))]
private lemma pltR_26_ok : checkPrimeLogRange 1458 56 pltR_26 = true := by decide
private def pltR_27 : List (ℕ × ℤ × ℤ) := [(1523, (7328437175 : ℤ), (7328437513 : ℤ)), (1531, (7333676218 : ℤ), (7333676556 : ℤ)), (1543, (7341483677 : ℤ), (7341484015 : ℤ)), (1549, (7345364663 : ℤ), (7345365001 : ℤ)), (1553, (7347943647 : ℤ), (7347943985 : ℤ)), (1559, (7351799692 : ℤ), (7351800030 : ℤ)), (1567, (7356918067 : ℤ), (7356918405 : ℤ))]
private lemma pltR_27_ok : checkPrimeLogRange 1514 56 pltR_27 = true := by decide
private def pltR_28 : List (ℕ × ℤ × ℤ) := [(1571, (7359467462 : ℤ), (7359467800 : ℤ)), (1579, (7364546837 : ℤ), (7364547175 : ℤ)), (1583, (7367076882 : ℤ), (7367077220 : ℤ)), (1597, (7375881972 : ℤ), (7375882310 : ℤ)), (1601, (7378383537 : ℤ), (7378383875 : ℤ)), (1607, (7382124189 : ℤ), (7382124527 : ℤ)), (1609, (7383367970 : ℤ), (7383368308 : ℤ)), (1613, (7385850901 : ℤ), (7385851239 : ℤ)), (1619, (7389563778 : ℤ), (7389564116 : ℤ)), (1621, (7390798345 : ℤ), (7390798683 : ℤ))]
private lemma pltR_28_ok : checkPrimeLogRange 1570 56 pltR_28 = true := by decide
private def pltR_29 : List (ℕ × ℤ × ℤ) := [(1627, (7394492931 : ℤ), (7394493269 : ℤ)), (1637, (7400620401 : ℤ), (7400620739 : ℤ)), (1657, (7412763841 : ℤ), (7412764179 : ℤ)), (1663, (7416378302 : ℤ), (7416378640 : ℤ)), (1667, (7418780705 : ℤ), (7418781043 : ℤ)), (1669, (7419979747 : ℤ), (7419980085 : ℤ))]
private lemma pltR_29_ok : checkPrimeLogRange 1626 56 pltR_29 = true := by decide
private def pltR_30 : List (ℕ × ℤ × ℤ) := [(1693, (7434257206 : ℤ), (7434257544 : ℤ)), (1697, (7436617088 : ℤ), (7436617426 : ℤ)), (1699, (7437794945 : ℤ), (7437795283 : ℤ)), (1709, (7443663506 : ℤ), (7443663844 : ℤ)), (1721, (7450660619 : ℤ), (7450660957 : ℤ)), (1723, (7451822059 : ℤ), (7451822397 : ℤ)), (1733, (7457609113 : ℤ), (7457609451 : ℤ))]
private lemma pltR_30_ok : checkPrimeLogRange 1682 56 pltR_30 = true := by decide
private def pltR_31 : List (ℕ × ℤ × ℤ) := [(1741, (7462214763 : ℤ), (7462215101 : ℤ)), (1747, (7465655133 : ℤ), (7465655471 : ℤ)), (1753, (7469083708 : ℤ), (7469084046 : ℤ)), (1759, (7472500567 : ℤ), (7472500905 : ℤ)), (1777, (7482681651 : ℤ), (7482681989 : ℤ)), (1783, (7486052440 : ℤ), (7486052778 : ℤ)), (1787, (7488293338 : ℤ), (7488293676 : ℤ)), (1789, (7489411906 : ℤ), (7489412244 : ℤ))]
private lemma pltR_31_ok : checkPrimeLogRange 1738 56 pltR_31 = true := by decide
private def pltR_32 : List (ℕ × ℤ × ℤ) := []
private lemma pltR_32_ok : checkPrimeLogRange 1794 6 pltR_32 = true := by decide

private def pltLt114 : List (ℕ × ℤ × ℤ) := pltR_0 ++ pltR_1
private def pltG_1 : List (ℕ × ℤ × ℤ) := pltR_2 ++ pltR_3 ++ pltR_4
private def pltG_2 : List (ℕ × ℤ × ℤ) := pltR_5 ++ pltR_6 ++ pltR_7
private def pltG_3 : List (ℕ × ℤ × ℤ) := pltR_8 ++ pltR_9 ++ pltR_10
private def pltG_4 : List (ℕ × ℤ × ℤ) := pltR_11 ++ pltR_12 ++ pltR_13
private def pltG_5 : List (ℕ × ℤ × ℤ) := pltR_14 ++ pltR_15 ++ pltR_16
private def pltG_6 : List (ℕ × ℤ × ℤ) := pltR_17 ++ pltR_18 ++ pltR_19
private def pltG_7 : List (ℕ × ℤ × ℤ) := pltR_20 ++ pltR_21 ++ pltR_22
private def pltG_8 : List (ℕ × ℤ × ℤ) := pltR_23 ++ pltR_24 ++ pltR_25
private def pltG_9 : List (ℕ × ℤ × ℤ) := pltR_26 ++ pltR_27 ++ pltR_28
private def pltG_10 : List (ℕ × ℤ × ℤ) := pltR_29 ++ pltR_30 ++ pltR_31
private def pltG_11 : List (ℕ × ℤ × ℤ) := pltR_32
private def pltChunks : List (List (ℕ × ℤ × ℤ)) := [pltLt114, pltG_1, pltG_2, pltG_3, pltG_4, pltG_5, pltG_6, pltG_7, pltG_8, pltG_9, pltG_10, pltG_11]
private def pltAll : List (ℕ × ℤ × ℤ) := pltChunks.flatten

private lemma pairwise_lt_append {l1 l2 : List ℕ} {M : ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hb1 : ∀ x ∈ l1, x < M) (hb2 : ∀ x ∈ l2, M ≤ x) :
    (l1 ++ l2).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  exact ⟨h1, h2, fun a ha b hb => lt_of_lt_of_le (hb1 a ha) (hb2 b hb)⟩

private lemma rangeValid_append {a b c : ℕ} {l1 l2 : List (ℕ × ℤ × ℤ)}
    (h1 : RangeValid a b l1) (h2 : RangeValid b c l2) :
    RangeValid a c (l1 ++ l2) := by
  rcases h1 with ⟨hab, v1, p1, c1⟩
  rcases h2 with ⟨hbc, v2, p2, c2⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hm | hm
    · obtain ⟨x1, x2, x3, x4, x5⟩ := v1 e hm
      exact ⟨x1, by omega, x3, x4, x5⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := v2 e hm
      exact ⟨by omega, x2, x3, x4, x5⟩
  · rw [List.map_append]
    exact pairwise_lt_append p1 p2
      (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact (v1 e he).2.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact (v2 e he).1)
  · intro p hpa hpc hp
    by_cases hpb : p < b
    · obtain ⟨e, he, rfl⟩ := c1 p hpa hpb hp
      exact ⟨e, List.mem_append_left l2 he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := c2 p (by omega) hpc hp
      exact ⟨e, List.mem_append_right l1 he, rfl⟩

private lemma pltLt114_valid : RangeValid 2 114 pltLt114 :=
  rangeValid_append
    (checkPrimeLogRange_sound 56 2 pltR_0 (by omega) pltR_0_ok)
    (checkPrimeLogRange_sound 56 58 pltR_1 (by omega) pltR_1_ok)
private lemma pltG_1_valid : RangeValid 114 282 pltG_1 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 114 pltR_2 (by omega) pltR_2_ok)
      (checkPrimeLogRange_sound 56 170 pltR_3 (by omega) pltR_3_ok))
    (checkPrimeLogRange_sound 56 226 pltR_4 (by omega) pltR_4_ok)
private lemma pltG_2_valid : RangeValid 282 450 pltG_2 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 282 pltR_5 (by omega) pltR_5_ok)
      (checkPrimeLogRange_sound 56 338 pltR_6 (by omega) pltR_6_ok))
    (checkPrimeLogRange_sound 56 394 pltR_7 (by omega) pltR_7_ok)
private lemma pltG_3_valid : RangeValid 450 618 pltG_3 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 450 pltR_8 (by omega) pltR_8_ok)
      (checkPrimeLogRange_sound 56 506 pltR_9 (by omega) pltR_9_ok))
    (checkPrimeLogRange_sound 56 562 pltR_10 (by omega) pltR_10_ok)
private lemma pltG_4_valid : RangeValid 618 786 pltG_4 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 618 pltR_11 (by omega) pltR_11_ok)
      (checkPrimeLogRange_sound 56 674 pltR_12 (by omega) pltR_12_ok))
    (checkPrimeLogRange_sound 56 730 pltR_13 (by omega) pltR_13_ok)
private lemma pltG_5_valid : RangeValid 786 954 pltG_5 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 786 pltR_14 (by omega) pltR_14_ok)
      (checkPrimeLogRange_sound 56 842 pltR_15 (by omega) pltR_15_ok))
    (checkPrimeLogRange_sound 56 898 pltR_16 (by omega) pltR_16_ok)
private lemma pltG_6_valid : RangeValid 954 1122 pltG_6 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 954 pltR_17 (by omega) pltR_17_ok)
      (checkPrimeLogRange_sound 56 1010 pltR_18 (by omega) pltR_18_ok))
    (checkPrimeLogRange_sound 56 1066 pltR_19 (by omega) pltR_19_ok)
private lemma pltG_7_valid : RangeValid 1122 1290 pltG_7 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 1122 pltR_20 (by omega) pltR_20_ok)
      (checkPrimeLogRange_sound 56 1178 pltR_21 (by omega) pltR_21_ok))
    (checkPrimeLogRange_sound 56 1234 pltR_22 (by omega) pltR_22_ok)
private lemma pltG_8_valid : RangeValid 1290 1458 pltG_8 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 1290 pltR_23 (by omega) pltR_23_ok)
      (checkPrimeLogRange_sound 56 1346 pltR_24 (by omega) pltR_24_ok))
    (checkPrimeLogRange_sound 56 1402 pltR_25 (by omega) pltR_25_ok)
private lemma pltG_9_valid : RangeValid 1458 1626 pltG_9 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 1458 pltR_26 (by omega) pltR_26_ok)
      (checkPrimeLogRange_sound 56 1514 pltR_27 (by omega) pltR_27_ok))
    (checkPrimeLogRange_sound 56 1570 pltR_28 (by omega) pltR_28_ok)
private lemma pltG_10_valid : RangeValid 1626 1794 pltG_10 :=
  rangeValid_append
    (rangeValid_append
      (checkPrimeLogRange_sound 56 1626 pltR_29 (by omega) pltR_29_ok)
      (checkPrimeLogRange_sound 56 1682 pltR_30 (by omega) pltR_30_ok))
    (checkPrimeLogRange_sound 56 1738 pltR_31 (by omega) pltR_31_ok)
private lemma pltG_11_valid : RangeValid 1794 1800 pltG_11 := checkPrimeLogRange_sound 6 1794 pltR_32 (by omega) pltR_32_ok

private lemma pltAll_valid : RangeValid 2 1800 pltAll := by
  have heq : pltAll = (pltLt114 ++ (pltG_1 ++ (pltG_2 ++ (pltG_3 ++ (pltG_4 ++ (pltG_5 ++ (pltG_6 ++ (pltG_7 ++ (pltG_8 ++ (pltG_9 ++ (pltG_10 ++ pltG_11))))))))))) := by
    simp only [pltAll, pltChunks, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [heq]
  exact (rangeValid_append pltLt114_valid (rangeValid_append pltG_1_valid (rangeValid_append pltG_2_valid (rangeValid_append pltG_3_valid (rangeValid_append pltG_4_valid (rangeValid_append pltG_5_valid (rangeValid_append pltG_6_valid (rangeValid_append pltG_7_valid (rangeValid_append pltG_8_valid (rangeValid_append pltG_9_valid (rangeValid_append pltG_10_valid pltG_11_valid)))))))))))

private lemma sum_primes_lt_eq_rangeValid {M B : ℕ} {L : List (ℕ × ℤ × ℤ)}
    (hL : RangeValid 2 M L) (hB : B ≤ M) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.range B).filter Nat.Prime, f p =
      ((L.filter (fun e => decide (e.1 < B))).map (fun e => f e.1)).sum := by
  set Lf := L.filter (fun e => decide (e.1 < B))
  have hnodup : (Lf.map Prod.fst).Nodup := by
    have hsub : Lf.Sublist L := List.filter_sublist
    exact (hL.2.2.1.sublist (hsub.map Prod.fst)).nodup
  have hset : (Lf.map Prod.fst).toFinset = (Finset.range B).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [List.mem_filter] at he
      exact ⟨of_decide_eq_true he.2, (hL.2.1 e he.1).2.2.1⟩
    · rintro ⟨hpB, hp⟩
      obtain ⟨e, he, rfl⟩ := hL.2.2.2 p hp.two_le (by omega) hp
      exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hpB⟩, rfl⟩
  rw [← hset, List.sum_toFinset f hnodup, List.map_map]
  rfl

private lemma card_primes_lt_eq_rangeValid {M B : ℕ} {L : List (ℕ × ℤ × ℤ)}
    (hL : RangeValid 2 M L) (hB : B ≤ M) :
    ((Finset.range B).filter Nat.Prime).card =
      (L.filter (fun e => decide (e.1 < B))).length := by
  have h := sum_primes_lt_eq_rangeValid hL hB (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at h
  exact_mod_cast h

/-- Chunked `ℕ` and `ℤ` summation (sums each chunk of ≤ 30 primes independently so addition-tree depth is `12 + 30 = 42`!). -/
private def sumChunksNat (g : ℕ × ℤ × ℤ → ℕ) (chunks : List (List (ℕ × ℤ × ℤ))) : ℕ :=
  chunks.foldl (fun acc ch => acc + ch.foldl (fun a e => a + g e) 0) 0

private def sumChunksInt (g : ℕ × ℤ × ℤ → ℤ) (chunks : List (List (ℕ × ℤ × ℤ))) : ℤ :=
  chunks.foldl (fun acc ch => acc + ch.foldl (fun a e => a + g e) 0) 0

private lemma foldl_add_nat_eq_sum {α : Type} (g : α → ℕ) :
    ∀ (xs : List α) (acc : ℕ), xs.foldl (fun a e => a + g e) acc = acc + (xs.map g).sum := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; omega

private lemma foldl_add_int_eq_sum {α : Type} (g : α → ℤ) :
    ∀ (xs : List α) (acc : ℤ), xs.foldl (fun a e => a + g e) acc = acc + (xs.map g).sum := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; ring

private lemma sumChunksNat_eq_sum (g : ℕ × ℤ × ℤ → ℕ) (chunks : List (List (ℕ × ℤ × ℤ))) :
    sumChunksNat g chunks = (chunks.flatten.map g).sum := by
  unfold sumChunksNat
  have h : ∀ (cs : List (List (ℕ × ℤ × ℤ))) (acc : ℕ),
      cs.foldl (fun a ch => a + ch.foldl (fun b e => b + g e) 0) acc = acc + (cs.flatten.map g).sum := by
    intro cs
    induction cs with
    | nil => intro acc; simp
    | cons ch rest ih =>
      intro acc
      simp only [List.foldl_cons, List.flatten_cons, List.map_append, List.sum_append]
      rw [ih, foldl_add_nat_eq_sum g ch 0, zero_add]; omega
  simpa using h chunks 0

private lemma sumChunksInt_eq_sum (g : ℕ × ℤ × ℤ → ℤ) (chunks : List (List (ℕ × ℤ × ℤ))) :
    sumChunksInt g chunks = (chunks.flatten.map g).sum := by
  unfold sumChunksInt
  have h : ∀ (cs : List (List (ℕ × ℤ × ℤ))) (acc : ℤ),
      cs.foldl (fun a ch => a + ch.foldl (fun b e => b + g e) 0) acc = acc + (cs.flatten.map g).sum := by
    intro cs
    induction cs with
    | nil => intro acc; simp
    | cons ch rest ih =>
      intro acc
      simp only [List.foldl_cons, List.flatten_cons, List.map_append, List.sum_append]
      rw [ih, foldl_add_int_eq_sum g ch 0, zero_add]; ring
  simpa using h chunks 0

private lemma sum_map_ite_eq_filter_nat {α : Type} (p : α → Bool) (g : α → ℕ) :
    ∀ (xs : List α), (xs.map (fun e => if p e then g e else 0)).sum = ((xs.filter p).map g).sum := by
  intro xs
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h : p x <;> simp [ih]

private lemma sum_map_ite_eq_filter_int {α : Type} (p : α → Bool) (g : α → ℤ) :
    ∀ (xs : List α), (xs.map (fun e => if p e then g e else 0)).sum = ((xs.filter p).map g).sum := by
  intro xs
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h : p x <;> simp [ih]

/-! ## Part 2: Verified Precomputed Log Table for `m!` and `superfactorial m` (`m ≤ 113`) -/

private def fsChunk_0 : List (ℤ × ℤ × ℤ) := [((0 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (0 : ℤ)), ((693147165 : ℤ), (693147195 : ℤ), (693147165 : ℤ)), ((1791759418 : ℤ), (1791759516 : ℤ), (2484906583 : ℤ)), ((3178053748 : ℤ), (3178053906 : ℤ), (5662960331 : ℤ)), ((4787491627 : ℤ), (4787491853 : ℤ), (10450451958 : ℤ)), ((6579251045 : ℤ), (6579251369 : ℤ), (17029703003 : ℤ)), ((8525161142 : ℤ), (8525161564 : ℤ), (25554864145 : ℤ)), ((10604602637 : ℤ), (10604603149 : ℤ), (36159466782 : ℤ)), ((12801827165 : ℤ), (12801827775 : ℤ), (48961293947 : ℤ)), ((15104412209 : ℤ), (15104412917 : ℤ), (64065706156 : ℤ)), ((17502307416 : ℤ), (17502308252 : ℤ), (81568013572 : ℤ)), ((19987213999 : ℤ), (19987214963 : ℤ), (101555227571 : ℤ)), ((22552163289 : ℤ), (22552164381 : ℤ), (124107390860 : ℤ)), ((25191220551 : ℤ), (25191221771 : ℤ), (149298611411 : ℤ)), ((27899270683 : ℤ), (27899272031 : ℤ), (177197882094 : ℤ)), ((30671859343 : ℤ), (30671860811 : ℤ), (207869741437 : ℤ)), ((33505072623 : ℤ), (33505074219 : ℤ), (241374814060 : ℤ)), ((36395444316 : ℤ), (36395446040 : ℤ), (277770258376 : ℤ)), ((39339883231 : ℤ), (39339885083 : ℤ), (317110141607 : ℤ)), ((42335615440 : ℤ), (42335617420 : ℤ), (359445757047 : ℤ)), ((45380137814 : ℤ), (45380139922 : ℤ), (404825894861 : ℤ)), ((48471180186 : ℤ), (48471182452 : ℤ), (453297075047 : ℤ)), ((51606674320 : ℤ), (51606676744 : ℤ), (504903749367 : ℤ)), ((54784728068 : ℤ), (54784730650 : ℤ), (559688477435 : ℤ)), ((58003603809 : ℤ), (58003606549 : ℤ), (617692081244 : ℤ)), ((61261700264 : ℤ), (61261703162 : ℤ), (678953781508 : ℤ)), ((64557537047 : ℤ), (64557540103 : ℤ), (743511318555 : ℤ)), ((67889741474 : ℤ), (67889744688 : ℤ), (811401060029 : ℤ)), ((71257037220 : ℤ), (71257040592 : ℤ), (882658097249 : ℤ))]
private def fsChunk_1 : List (ℤ × ℤ × ℤ) := [((74658234517 : ℤ), (74658238047 : ℤ), (957316331766 : ℤ)), ((78092221637 : ℤ), (78092225325 : ℤ), (1035408553403 : ℤ)), ((81557957462 : ℤ), (81557961300 : ℤ), (1116966510865 : ℤ)), ((85054464944 : ℤ), (85054468940 : ℤ), (1202020975809 : ℤ)), ((88580825389 : ℤ), (88580829543 : ℤ), (1290601801198 : ℤ)), ((92136173370 : ℤ), (92136177682 : ℤ), (1382737974568 : ℤ)), ((95719692228 : ℤ), (95719696698 : ℤ), (1478457666796 : ℤ)), ((99330610061 : ℤ), (99330614689 : ℤ), (1577788276857 : ℤ)), ((102968196141 : ℤ), (102968200927 : ℤ), (1680756472998 : ℤ)), ((106631757707 : ℤ), (106631762651 : ℤ), (1787388230705 : ℤ)), ((110320637081 : ℤ), (110320642183 : ℤ), (1897708867786 : ℤ)), ((114034209067 : ℤ), (114034214327 : ℤ), (2011743076853 : ℤ)), ((117771878606 : ℤ), (117771884024 : ℤ), (2129514955459 : ℤ)), ((121533078622 : ℤ), (121533084228 : ℤ), (2251048034081 : ℤ)), ((125317268159 : ℤ), (125317273953 : ℤ), (2376365302240 : ℤ)), ((129123930550 : ℤ), (129123936532 : ℤ), (2505489232790 : ℤ)), ((132952571849 : ℤ), (132952578019 : ℤ), (2638441804639 : ℤ)), ((136802719352 : ℤ), (136802725710 : ℤ), (2775244523991 : ℤ)), ((140673920265 : ℤ), (140673926811 : ℤ), (2915918444256 : ℤ)), ((144565740465 : ℤ), (144565747199 : ℤ), (3060484184721 : ℤ)), ((148477763371 : ℤ), (148477770293 : ℤ), (3208961948092 : ℤ)), ((152409588905 : ℤ), (152409596015 : ℤ), (3361371536997 : ℤ)), ((156360832525 : ℤ), (156360839823 : ℤ), (3517732369522 : ℤ)), ((160331124339 : ℤ), (160331131825 : ℤ), (3678063493861 : ℤ)), ((164320108287 : ℤ), (164320115961 : ℤ), (3842383602148 : ℤ)), ((168327441372 : ℤ), (168327449234 : ℤ), (4010711043520 : ℤ)), ((172352792964 : ℤ), (172352801014 : ℤ), (4183063836484 : ℤ)), ((176395844132 : ℤ), (176395852370 : ℤ), (4359459680616 : ℤ)), ((180456287043 : ℤ), (180456295469 : ℤ), (4539915967659 : ℤ)), ((184533824387 : ℤ), (184533833001 : ℤ), (4724449792046 : ℤ))]
private def fsChunk_2 : List (ℤ × ℤ × ℤ) := [((188628168849 : ℤ), (188628177651 : ℤ), (4913077960895 : ℤ)), ((192739042612 : ℤ), (192739051602 : ℤ), (5105817003507 : ℤ)), ((196866176897 : ℤ), (196866186075 : ℤ), (5302683180404 : ℤ)), ((201009311523 : ℤ), (201009320889 : ℤ), (5503692491927 : ℤ)), ((205168194513 : ℤ), (205168204059 : ℤ), (5708860686440 : ℤ)), ((209342581688 : ℤ), (209342591422 : ℤ), (5918203268128 : ℤ)), ((213532236335 : ℤ), (213532246257 : ℤ), (6131735504463 : ℤ)), ((217736928859 : ℤ), (217736938969 : ℤ), (6349472433322 : ℤ)), ((221956436469 : ℤ), (221956446767 : ℤ), (6571428869791 : ℤ)), ((226190542879 : ℤ), (226190553365 : ℤ), (6797619412670 : ℤ)), ((230439038025 : ℤ), (230439048699 : ℤ), (7028058450695 : ℤ)), ((234701717806 : ℤ), (234701728668 : ℤ), (7262760168501 : ℤ)), ((238978383829 : ℤ), (238978394879 : ℤ), (7501738552330 : ℤ)), ((243268843175 : ℤ), (243268854413 : ℤ), (7745007395505 : ℤ)), ((247572908173 : ℤ), (247572919599 : ℤ), (7992580303678 : ℤ)), ((251890396191 : ℤ), (251890407805 : ℤ), (8244470699869 : ℤ)), ((256221129436 : ℤ), (256221141238 : ℤ), (8500691829305 : ℤ)), ((260564934763 : ℤ), (260564946753 : ℤ), (8761256764068 : ℤ)), ((264921643494 : ℤ), (264921655672 : ℤ), (9026178407562 : ℤ)), ((269291091250 : ℤ), (269291103616 : ℤ), (9295469498812 : ℤ)), ((273673117789 : ℤ), (273673130343 : ℤ), (9569142616601 : ℤ)), ((278067566847 : ℤ), (278067579589 : ℤ), (9847210183448 : ℤ)), ((282474285998 : ℤ), (282474298928 : ℤ), (10129684469446 : ℤ)), ((286893126511 : ℤ), (286893139629 : ℤ), (10416577595957 : ℤ)), ((291323943215 : ℤ), (291323956521 : ℤ), (10707901539172 : ℤ)), ((295766594375 : ℤ), (295766607869 : ℤ), (11003668133547 : ℤ)), ((300220941556 : ℤ), (300220955268 : ℤ), (11303889075103 : ℤ)), ((304686849561 : ℤ), (304686863491 : ℤ), (11608575924664 : ℤ)), ((309164186263 : ℤ), (309164200411 : ℤ), (11917740110927 : ℤ)), ((313652822519 : ℤ), (313652836885 : ℤ), (12231392933446 : ℤ))]
private def fsChunk_3 : List (ℤ × ℤ × ℤ) := [((318152632075 : ℤ), (318152646659 : ℤ), (12549545565521 : ℤ)), ((322663491468 : ℤ), (322663506270 : ℤ), (12872209056989 : ℤ)), ((327185279932 : ℤ), (327185294952 : ℤ), (13199394336921 : ℤ)), ((331717879312 : ℤ), (331717894550 : ℤ), (13531112216233 : ℤ)), ((336261173980 : ℤ), (336261189436 : ℤ), (13867373390213 : ℤ)), ((340815050757 : ℤ), (340815066431 : ℤ), (14208188440970 : ℤ)), ((345379398835 : ℤ), (345379414727 : ℤ), (14553567839805 : ℤ)), ((349954109700 : ℤ), (349954125810 : ℤ), (14903521949505 : ℤ)), ((354539077065 : ℤ), (354539093393 : ℤ), (15258061026570 : ℤ)), ((359134196801 : ℤ), (359134213347 : ℤ), (15617195223371 : ℤ)), ((363739366872 : ℤ), (363739383636 : ℤ), (15980934590243 : ℤ)), ((368354487275 : ℤ), (368354504257 : ℤ), (16349289077518 : ℤ)), ((372979459974 : ℤ), (372979477174 : ℤ), (16722268537492 : ℤ)), ((377614188848 : ℤ), (377614206266 : ℤ), (17099882726340 : ℤ)), ((382258579633 : ℤ), (382258597269 : ℤ), (17482141305973 : ℤ)), ((386912539868 : ℤ), (386912557722 : ℤ), (17869053845841 : ℤ)), ((391575978847 : ℤ), (391575996919 : ℤ), (18260629824688 : ℤ)), ((396248807566 : ℤ), (396248825856 : ℤ), (18656878632254 : ℤ)), ((400930938679 : ℤ), (400930957187 : ℤ), (19057809570933 : ℤ)), ((405622286446 : ℤ), (405622305172 : ℤ), (19463431857379 : ℤ)), ((410322766696 : ℤ), (410322785640 : ℤ), (19873754624075 : ℤ)), ((415032296782 : ℤ), (415032315944 : ℤ), (20288786920857 : ℤ)), ((419750795539 : ℤ), (419750814919 : ℤ), (20708537716396 : ℤ)), ((424478183243 : ℤ), (424478202841 : ℤ), (21133015899639 : ℤ))]

private def checkFacSupList : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ × ℤ) → Bool
  | _, _, _, _, [] => true
  | m, pfLo, pfHi, psLo, (fLo, fHi, sLo) :: rest =>
      let b := lnBounds m
      let ok := if m == 0 then decide (fLo ≤ 0 ∧ 0 ≤ fHi ∧ sLo ≤ 0)
                else decide (fLo ≤ pfLo + b.1 ∧ pfHi + b.2 ≤ fHi ∧ sLo ≤ psLo + fLo)
      ok && checkFacSupList (m + 1) fLo fHi sLo rest

private lemma fsChunk_0_ok : checkFacSupList 0 0 0 0 fsChunk_0 = true := by decide
private lemma fsChunk_1_ok : checkFacSupList 30 (71257037220 : ℤ) (71257040592 : ℤ) (882658097249 : ℤ) fsChunk_1 = true := by decide
private lemma fsChunk_2_ok : checkFacSupList 60 (184533824387 : ℤ) (184533833001 : ℤ) (4724449792046 : ℤ) fsChunk_2 = true := by decide
private lemma fsChunk_3_ok : checkFacSupList 90 (313652822519 : ℤ) (313652836885 : ℤ) (12231392933446 : ℤ) fsChunk_3 = true := by decide

private def getFacSup (m : ℕ) : ℤ × ℤ × ℤ :=
  if m < 30 then fsChunk_0.getD m (0, 0, 0)
  else if m < 60 then fsChunk_1.getD (m - 30) (0, 0, 0)
  else if m < 90 then fsChunk_2.getD (m - 60) (0, 0, 0)
  else fsChunk_3.getD (m - 90) (0, 0, 0)

private lemma checkFacSupList_sound :
    ∀ (xs : List (ℤ × ℤ × ℤ)) (m : ℕ) (pfLo pfHi psLo : ℤ),
      m + xs.length ≤ 114 →
      (m = 0 ∨
        ((pfLo : ℝ) / (SCALE : ℝ) ≤ Real.log ((m - 1).factorial : ℝ) ∧
         Real.log ((m - 1).factorial : ℝ) ≤ (pfHi : ℝ) / (SCALE : ℝ) ∧
         (psLo : ℝ) / (SCALE : ℝ) ≤ Real.log (superfactorial (m - 1) : ℝ))) →
      checkFacSupList m pfLo pfHi psLo xs = true →
      ∀ k < xs.length,
        let e := xs.getD k (0, 0, 0)
        (e.1 : ℝ) / (SCALE : ℝ) ≤ Real.log ((m + k).factorial : ℝ) ∧
        Real.log ((m + k).factorial : ℝ) ≤ (e.2.1 : ℝ) / (SCALE : ℝ) ∧
        (e.2.2 : ℝ) / (SCALE : ℝ) ≤ Real.log (superfactorial (m + k) : ℝ) := by
  intro xs
  induction xs with
  | nil => intro m _ _ _ _ _ _ k hk; simp at hk
  | cons head rest ih =>
    rcases head with ⟨fLo, fHi, sLo⟩
    intro m pfLo pfHi psLo hlen hprev hchk k hk
    unfold checkFacSupList at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    have hcur :
        (fLo : ℝ) / (SCALE : ℝ) ≤ Real.log (m.factorial : ℝ) ∧
        Real.log (m.factorial : ℝ) ≤ (fHi : ℝ) / (SCALE : ℝ) ∧
        (sLo : ℝ) / (SCALE : ℝ) ≤ Real.log (superfactorial m : ℝ) := by
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        have hsf0 : superfactorial 0 = 1 := by simp [superfactorial]
        rw [Nat.factorial_zero, hsf0, Nat.cast_one, Real.log_one]
        refine ⟨?_, ?_, ?_⟩
        · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok.1) scale_pos.le
        · exact div_nonneg (by exact_mod_cast hok.2.1) scale_pos.le
        · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok.2.2) scale_pos.le
      · have hm_beq : (m == 0) = false := beq_false_of_ne hm0
        simp only [hm_beq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        rcases hprev with rfl | ⟨hpfLo, hpfHi, hpsLo⟩
        · exact absurd rfl hm0
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_lt : m < 2 ^ 81 := lt_trans (by simp at hlen; omega : m < 114) (by decide)
          have hln := lnBounds_spec hm1 hm_lt
          have hfac_eq : Real.log (m.factorial : ℝ) =
              Real.log ((m - 1).factorial : ℝ) + Real.log (m : ℝ) := by
            have h1 : m.factorial = (m - 1).factorial * m := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ, mul_comm]
              congr 1; omega
            rw [h1, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast hm0)]
          have hsup_eq : Real.log (superfactorial m : ℝ) =
              Real.log (superfactorial (m - 1) : ℝ) + Real.log (m.factorial : ℝ) := by
            unfold superfactorial
            have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.prod_insert (by simp; omega), Nat.cast_mul,
                Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero _)
                  (by exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun r _ => Nat.factorial_ne_zero r)),
                add_comm]
          have hfLo_r : (fLo : ℝ) / (SCALE : ℝ) ≤ Real.log (m.factorial : ℝ) := by
            have hc : (fLo : ℝ) ≤ (pfLo : ℝ) + ((lnBounds m).1 : ℝ) := by exact_mod_cast hok.1
            have hd := div_le_div_of_nonneg_right hc scale_pos.le
            rw [add_div] at hd; linarith
          have hfHi_r : Real.log (m.factorial : ℝ) ≤ (fHi : ℝ) / (SCALE : ℝ) := by
            have hc : (pfHi : ℝ) + ((lnBounds m).2 : ℝ) ≤ (fHi : ℝ) := by exact_mod_cast hok.2.1
            have hd := div_le_div_of_nonneg_right hc scale_pos.le
            rw [add_div] at hd; linarith
          have hsLo_r : (sLo : ℝ) / (SCALE : ℝ) ≤ Real.log (superfactorial m : ℝ) := by
            have hc : (sLo : ℝ) ≤ (psLo : ℝ) + (fLo : ℝ) := by exact_mod_cast hok.2.2
            have hd := div_le_div_of_nonneg_right hc scale_pos.le
            rw [add_div] at hd; linarith
          exact ⟨hfLo_r, hfHi_r, hsLo_r⟩
    cases k with
    | zero => simpa using hcur
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have hrec := ih (m + 1) fLo fHi sLo (by simp at hlen ⊢; omega) (Or.inr (by simpa using hcur)) hrest k' hk'
      have hadd : m + (k' + 1) = m + 1 + k' := by omega
      rw [hadd]
      simpa [List.getD] using hrec

private lemma getFacSup_spec {m : ℕ} (hm : m ≤ 113) :
    let e := getFacSup m
    (e.1 : ℝ) / (SCALE : ℝ) ≤ Real.log (m.factorial : ℝ) ∧
    Real.log (m.factorial : ℝ) ≤ (e.2.1 : ℝ) / (SCALE : ℝ) ∧
    (e.2.2 : ℝ) / (SCALE : ℝ) ≤ Real.log (superfactorial m : ℝ) := by
  have h0 := checkFacSupList_sound fsChunk_0 0 0 0 0 (by decide) (Or.inl rfl) fsChunk_0_ok
  have h0_29 := h0 29 (by decide)
  have h1 := checkFacSupList_sound fsChunk_1 30 _ _ _ (by decide) (Or.inr (by simpa [fsChunk_0] using h0_29)) fsChunk_1_ok
  have h1_29 := h1 29 (by decide)
  have h2 := checkFacSupList_sound fsChunk_2 60 _ _ _ (by decide) (Or.inr (by simpa [fsChunk_1] using h1_29)) fsChunk_2_ok
  have h2_29 := h2 29 (by decide)
  have h3 := checkFacSupList_sound fsChunk_3 90 _ _ _ (by decide) (Or.inr (by simpa [fsChunk_2] using h2_29)) fsChunk_3_ok
  unfold getFacSup
  if hm30 : m < 30 then
    simp only [hm30, ↓reduceIte]; simpa using h0 m (by simpa [fsChunk_0] using hm30)
  else if hm60 : m < 60 then
    simp only [hm30, hm60, ↓reduceIte]
    have h := h1 (m - 30) (by simp [fsChunk_1]; omega)
    rwa [show 30 + (m - 30) = m by omega] at h
  else if hm90 : m < 90 then
    simp only [hm30, hm60, hm90, ↓reduceIte]
    have h := h2 (m - 60) (by simp [fsChunk_2]; omega)
    rwa [show 60 + (m - 60) = m by omega] at h
  else
    simp only [hm30, hm60, hm90, ↓reduceIte]
    have h := h3 (m - 90) (by simp [fsChunk_3]; omega)
    rwa [show 90 + (m - 90) = m by omega] at h

/-! ## Part 3: Zero-Table 25-Block Closure for ALL `114 ≤ i ≤ 1799` (Strict `p > i`, ZERO PNT) -/

private def LN_2PI_LO_Z : ℤ := 1837800000
private def LN3_LO_Z : ℤ := (lnBounds 3).1
private def LN3_HI_Z : ℤ := (lnBounds 3).2
private def LN23_LO_Z : ℤ := LN2_LO - LN3_HI_Z
private def LN23_HI_Z : ℤ := LN2_HI - LN3_LO_Z
private def LN32_HI_Z : ℤ := LN3_HI_Z - LN2_LO
private def LN4_LO_Z : ℤ := 2 * LN2_LO

private lemma rLb_const_bounds :
    (LN_2PI_LO_Z : ℝ) / (SCALE : ℝ) ≤ Real.log (2 * Real.pi) ∧
    (LN23_LO_Z : ℝ) / (SCALE : ℝ) ≤ Real.log (2 / 3) ∧
    Real.log (2 / 3) ≤ (LN23_HI_Z : ℝ) / (SCALE : ℝ) ∧
    Real.log (3 / 2) ≤ (LN32_HI_Z : ℝ) / (SCALE : ℝ) ∧
    (LN4_LO_Z : ℝ) / (SCALE : ℝ) ≤ Real.log 4 := by
  have h2 := ln2_bounds
  have h3 := lnBounds_spec (m := 3) (by decide) (by decide)
  have h2pi := log_two_pi_bounds.1
  have hlog23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (LN_2PI_LO_Z : ℝ) / (SCALE : ℝ) = (18378 / 10000 : ℝ) := by norm_num [LN_2PI_LO_Z, SCALE]
    linarith
  · simp only [LN23_LO_Z, LN3_HI_Z, Int.cast_sub, sub_div]; linarith
  · simp only [LN23_HI_Z, LN3_LO_Z, Int.cast_sub, sub_div]; linarith
  · simp only [LN32_HI_Z, LN3_HI_Z, Int.cast_sub, sub_div]; linarith
  · simp only [LN4_LO_Z, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith

private def rLbScaledLo (A : ℕ) : ℤ :=
  let lnA_lo := (lnBounds A).1
  let t1 := divFloorZ (((A - 1 : ℕ) : ℤ) * lnA_lo) (2 * (A + 1))
  let t2 := LN23_LO_Z + divFloorZ LN_2PI_LO_Z 2 - (SCALE : ℤ)
  let t3 := -divCeilZ ((SCALE : ℤ) + LN23_HI_Z) (A + 1)
  let t4 := -divCeilZ ((A : ℤ) * (SCALE : ℤ)) (A * A - 1)
  let t5 := -divCeilZ (SCALE : ℤ) (12 * A)
  t1 + t2 + t3 + t4 + t5

private lemma rLbScaledLo_le {A : ℕ} (hA : 20 ≤ A) (hA2 : A < 2 ^ 81) :
    (rLbScaledLo A : ℝ) / (SCALE : ℝ) ≤ R_lb (A : ℝ) := by
  unfold rLbScaledLo R_lb
  dsimp only
  obtain ⟨h2pi, h23lo, h23hi, _, _⟩ := rLb_const_bounds
  have hlnA := (lnBounds_spec (by omega : 1 ≤ A) hA2).1
  have hA_r : (20 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA1_pos : (0 : ℝ) < (A : ℝ) + 1 := by linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA2_pos : (0 : ℝ) < (A : ℝ) ^ 2 - 1 := by nlinarith
  have hsubA : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A)]; simp
  have h1 : (divFloorZ (((A - 1 : ℕ) : ℤ) * (lnBounds A).1) (2 * (A + 1)) : ℝ) / (SCALE : ℝ) ≤
      (1 / 2 - 1 / ((A : ℝ) + 1)) * Real.log (A : ℝ) := by
    have hf := divFloorZ_le (a := ((A - 1 : ℕ) : ℤ) * (lnBounds A).1) (b := 2 * (A + 1)) (by omega)
    have hcoeff : (1 / 2 - 1 / ((A : ℝ) + 1)) = ((A : ℝ) - 1) / (2 * ((A : ℝ) + 1)) := by
      field_simp [ne_of_gt hA1_pos]; ring
    rw [hcoeff]
    have hdiv := div_le_div_of_nonneg_right hf scale_pos.le
    push_cast at hdiv
    rw [hsubA] at hdiv
    have hmul : ((A : ℝ) - 1) * ((lnBounds A).1 : ℝ) / (2 * ((A : ℝ) + 1)) / (SCALE : ℝ) =
        ((A : ℝ) - 1) / (2 * ((A : ℝ) + 1)) * (((lnBounds A).1 : ℝ) / (SCALE : ℝ)) := by ring
    rw [hmul] at hdiv
    have hcn : (0 : ℝ) ≤ ((A : ℝ) - 1) / (2 * ((A : ℝ) + 1)) := by
      apply div_nonneg <;> linarith
    exact le_trans hdiv (mul_le_mul_of_nonneg_left hlnA hcn)
  have h2 : ((LN23_LO_Z + divFloorZ LN_2PI_LO_Z 2 - (SCALE : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) ≤
      Real.log (2 / 3) + Real.log (2 * Real.pi) / 2 - 1 := by
    have hf := divFloorZ_le (a := LN_2PI_LO_Z) (b := 2) (by decide)
    have hf' := div_le_div_of_nonneg_right hf scale_pos.le
    push_cast at hf' ⊢
    rw [sub_div, add_div, div_self (ne_of_gt scale_pos)]
    have : (LN_2PI_LO_Z : ℝ) / 2 / (SCALE : ℝ) = ((LN_2PI_LO_Z : ℝ) / (SCALE : ℝ)) / 2 := by ring
    linarith
  have h3 : (1 + Real.log (2 / 3)) / ((A : ℝ) + 1) ≤
      (divCeilZ ((SCALE : ℤ) + LN23_HI_Z) (A + 1) : ℝ) / (SCALE : ℝ) := by
    have hc := le_divCeilZ (a := (SCALE : ℤ) + LN23_HI_Z) (b := A + 1) (by omega)
    have hc' := div_le_div_of_nonneg_right hc scale_pos.le
    push_cast at hc'
    have heq : ((SCALE : ℝ) + (LN23_HI_Z : ℝ)) / ((A : ℝ) + 1) / (SCALE : ℝ) =
        (1 + (LN23_HI_Z : ℝ) / (SCALE : ℝ)) / ((A : ℝ) + 1) := by
      field_simp [ne_of_gt scale_pos, ne_of_gt hA1_pos]
    rw [heq] at hc'
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hA1_pos.le) hc'
  have h4 : (A : ℝ) / ((A : ℝ) ^ 2 - 1) ≤
      (divCeilZ ((A : ℤ) * (SCALE : ℤ)) (A * A - 1) : ℝ) / (SCALE : ℝ) := by
    have hAA : 2 ≤ A * A := by nlinarith
    have hc := le_divCeilZ (a := (A : ℤ) * (SCALE : ℤ)) (b := A * A - 1) (by omega)
    have hc' := div_le_div_of_nonneg_right hc scale_pos.le
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ A * A)] at hc'
    push_cast at hc'
    have heq : (A : ℝ) * (SCALE : ℝ) / ((A : ℝ) * (A : ℝ) - 1) / (SCALE : ℝ) =
        (A : ℝ) / ((A : ℝ) ^ 2 - 1) := by
      have : (A : ℝ) * (A : ℝ) - 1 = (A : ℝ) ^ 2 - 1 := by ring
      rw [this]; field_simp [ne_of_gt scale_pos, ne_of_gt hA2_pos]
    rwa [heq] at hc'
  have h5 : 1 / (12 * (A : ℝ)) ≤ (divCeilZ (SCALE : ℤ) (12 * A) : ℝ) / (SCALE : ℝ) := by
    have hc := le_divCeilZ (a := (SCALE : ℤ)) (b := 12 * A) (by omega)
    have hc' := div_le_div_of_nonneg_right hc scale_pos.le
    push_cast at hc'
    have heq : (SCALE : ℝ) / (12 * (A : ℝ)) / (SCALE : ℝ) = 1 / (12 * (A : ℝ)) := by
      field_simp [ne_of_gt scale_pos, ne_of_gt hA_pos]
    rwa [heq] at hc'
  have h2_sep : (LN23_LO_Z : ℝ) / (SCALE : ℝ) + (divFloorZ LN_2PI_LO_Z 2 : ℝ) / (SCALE : ℝ) - 1 ≤
      Real.log (2 / 3) + Real.log (2 * Real.pi) / 2 - 1 := by
    push_cast at h2
    rw [sub_div, add_div, div_self (ne_of_gt scale_pos)] at h2
    exact h2
  push_cast
  rw [add_div] at h3
  simp only [add_div, sub_div, neg_div]
  rw [div_self (ne_of_gt scale_pos)]
  linarith

private lemma lhs_main_mono_in_i {n A B i : ℕ}
    (hA : 2 ≤ A) (hAi : A ≤ i) (hiB : i ≤ B) (h3B : 3 * B ≤ n) :
    (((A : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (A : ℝ)) ≤
      (((i : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hA_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAi_r : (A : ℝ) ≤ (i : ℝ) := by exact_mod_cast hAi
  have hiB_r : (i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hiB
  set f : ℝ → ℝ := fun x => ((x - 1) / 3) * (Real.log (n : ℝ) - Real.log x)
  have hf_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((Real.log (n : ℝ) - Real.log x - (x - 1) / x) / 3) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ => (y - 1) / 3) (1 / 3) x := by
      have h : HasDerivAt (fun y : ℝ => (y - 1) / 3) ((1 - 0) / 3) x :=
        ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).div_const (3 : ℝ)
      simpa using h
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (n : ℝ) - Real.log y) (0 - x⁻¹) x :=
      (hasDerivAt_const x (Real.log (n : ℝ))).sub (Real.hasDerivAt_log (ne_of_gt hx))
    have hm := hd1.mul hd2
    have hval : (1 / 3) * (Real.log (n : ℝ) - Real.log x) + ((x - 1) / 3) * (0 - x⁻¹) =
        (Real.log (n : ℝ) - Real.log x - (x - 1) / x) / 3 := by
      field_simp [ne_of_gt hx]; ring
    rwa [hval] at hm
  have hmono : MonotoneOn f (Set.Icc (A : ℝ) (i : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (A : ℝ) (i : ℝ))
    · exact fun x hx => (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx_pos : 0 < x := by linarith [hx'.1]
      rw [(hf_deriv x hx_pos).deriv]
      have h3x : 3 * x ≤ (n : ℝ) := by
        have h3B_r : 3 * (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3B
        linarith [hx'.2]
      have hlog_ge : Real.log 3 ≤ Real.log (n : ℝ) - Real.log x := by
        rw [← Real.log_div (ne_of_gt hn_pos) (ne_of_gt hx_pos)]
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hx_pos).mpr (by linarith))
      have hfrac_lt : (x - 1) / x < 1 := by
        rw [div_lt_one hx_pos]; linarith
      linarith [log_3_bounds.1]
  have hle := hmono ⟨le_rfl, hAi_r⟩ ⟨hAi_r, le_rfl⟩ hAi_r
  dsimp only [f] at hle
  rw [Real.log_div (ne_of_gt hn_pos) (by linarith : (A : ℝ) ≠ 0),
      Real.log_div (ne_of_gt hn_pos) (by linarith : (i : ℝ) ≠ 0)]
  exact hle

private def blockConstScaledLo (A B N0 : ℕ) : ℤ :=
  let ln_num_lo := (lnBounds (N0 - B)).1
  let ln_n0_hi := (lnBounds N0).2
  let c_pair_lo := divFloorZ (ln_num_lo - ln_n0_hi) 2
  let inner_lo := divFloorZ LN4_LO_Z 3 - LN32_HI_Z - divCeilZ (SCALE : ℤ) (A - 1)
  let c_lin_lo := divFloorZ (2 * inner_lo) 3
  let c_lo := c_pair_lo + c_lin_lo
  let c_term := if 0 ≤ c_lo then c_lo * (A : ℤ) else c_lo * (B : ℤ)
  let lnA_hi := (lnBounds A).2
  c_term + rLbScaledLo A - divCeilZ (((A - 1 : ℕ) : ℤ) * lnA_hi) 3

private def blockRhsScaledHi (n B : ℕ) : ℤ :=
  let LB := 2 * B / 3
  sumChunksInt (fun e =>
    if e.1 ≤ B then
      let k := floorLogP n e.1
      let mult := if LB < e.1 then k - 1 else k
      (mult : ℤ) * e.2.2
    else 0) pltChunks

private def checkBlockGrid (A B : ℕ) (constLo na : ℤ) : List ℕ → Bool
  | [] => false
  | [_] => true
  | n1 :: n2 :: rest =>
      decide (n1 < n2 ∧ (n2 : ℤ) ≤ na) &&
      decide (3 * blockRhsScaledHi (n2 - 1) B < ((A - 1 : ℕ) : ℤ) * (lnBounds n1).1 + 3 * constLo) &&
      checkBlockGrid A B constLo na (n2 :: rest)

private def checkBlockCert (A B b : ℕ) (grid : List ℕ) : Bool :=
  let N0 : ℕ := 42000
  let na : ℕ := 2 ^ b
  let LB := 2 * B / 3
  let piB : ℕ := sumChunksNat (fun e => if e.1 ≤ B then 1 else 0) pltChunks
  let savLo : ℤ := sumChunksInt (fun e => if e.1 ≤ B then (if LB < e.1 then e.2.1 else 0) else 0) pltChunks
  let constLo := blockConstScaledLo A B N0
  decide (20 ≤ A ∧ A ≤ B ∧ B ≤ 1799 ∧ b ≤ 80 ∧ N0 < na ∧ 3 * piB < A - 1) &&
  (grid.head? == some N0) && (grid.getLast? == some na) &&
  decide (3 * (piB : ℤ) * (b : ℤ) * LN2_HI - 3 * savLo <
    ((A - 1 : ℕ) : ℤ) * (b : ℤ) * LN2_LO + 3 * constLo) &&
  checkBlockGrid A B constLo (na : ℤ) grid

private lemma grid_interval_exists {n : ℕ} :
    ∀ (grid : List ℕ) (lo hi : ℕ),
      grid.head? = some lo → grid.getLast? = some hi → lo ≤ n → n < hi →
      ∃ n1 n2, (n1, n2) ∈ grid.zip grid.tail ∧ n1 ≤ n ∧ n < n2 := by
  intro grid
  induction grid with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    intro lo hi hhead hlast hlo hhi
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst lo
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      omega
    | cons b rest' =>
      by_cases hnb : n < b
      · exact ⟨a, b, by simp, hlo, hnb⟩
      · have hlast' : (b :: rest').getLast? = some hi := by
          simpa [List.getLast?_cons_cons] using hlast
        obtain ⟨n1, n2, hmem, h1, h2⟩ := ih b hi rfl hlast' (by omega) hhi
        exact ⟨n1, n2, List.mem_cons_of_mem _ hmem, h1, h2⟩

private lemma checkBlockGrid_pair {A B : ℕ} {constLo na : ℤ} :
    ∀ {grid : List ℕ}, checkBlockGrid A B constLo na grid = true →
      ∀ {n1 n2 : ℕ}, (n1, n2) ∈ grid.zip grid.tail →
        n1 < n2 ∧ (n2 : ℤ) ≤ na ∧
        3 * blockRhsScaledHi (n2 - 1) B < ((A - 1 : ℕ) : ℤ) * (lnBounds n1).1 + 3 * constLo := by
  intro grid
  induction grid with
  | nil => intro h; simp [checkBlockGrid] at h
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ hmem; simp at hmem
    | cons b rest' =>
      intro hchk n1 n2 hmem
      unfold checkBlockGrid at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · exact ⟨h1, h2, h3⟩
      · exact ih hrest hmem'

private lemma block_lhs_lb {n i j A B : ℕ}
    (hce : IsCounterexampleAt (i + 1) n i j)
    (hA20 : 20 ≤ A) (hAi : A ≤ i) (hiB : i ≤ B) (hB1799 : B ≤ 1799) (hn42k : 42000 ≤ n) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    (((A : ℝ) - 1) / 3) * Real.log (n : ℝ) + (blockConstScaledLo A B 42000 : ℝ) / (SCALE : ℝ) <
      (1 / (E : ℝ)) *
        ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
          (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) := by
  intro L E
  have hgen := L2_5_general_phi_lb hce (by omega : 20 ≤ i)
  have hmain := lhs_main_mono_in_i (n := n) (A := A) (B := B) (i := i)
    (by omega) hAi hiB (by omega)
  have hA_r : (20 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA20
  have hAi_r : (A : ℝ) ≤ (i : ℝ) := by exact_mod_cast hAi
  have hiB_r : (i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hiB
  have hsubA : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A)]; simp
  have hR_mono : R_lb (A : ℝ) ≤ R_lb (i : ℝ) := R_lb_mono (by linarith) hAi_r
  have hR_lo := rLbScaledLo_le hA20 (lt_trans (by omega : A < 1800) (by decide))
  obtain ⟨_, _, _, h32hi, h4lo⟩ := rLb_const_bounds
  have hpair_ge : ((divFloorZ ((lnBounds (42000 - B)).1 - (lnBounds 42000).2) 2 : ℤ) : ℝ) / (SCALE : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) := by
    have hfrac : ((42000 - B : ℕ) : ℝ) / (42000 : ℝ) ≤ 1 - ((i : ℝ) - 1) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : B ≤ 42000)]
      have h1 : ((i : ℝ) - 1) / (n : ℝ) ≤ (B : ℝ) / 42000 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n)) (by norm_num)]
        have hn_r : (42000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn42k
        nlinarith
      linarith
    have hnum_pos : (0 : ℝ) < ((42000 - B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 42000 - B)
    have hlog_ge : Real.log ((42000 - B : ℕ) : ℝ) - Real.log (42000 : ℝ) ≤
        Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.log_div (ne_of_gt hnum_pos) (by norm_num)]
      exact Real.log_le_log (div_pos hnum_pos (by norm_num)) hfrac
    have hl1 := (lnBounds_spec (by omega : 1 ≤ 42000 - B) (lt_trans (by omega : 42000 - B < 42001) (by decide))).1
    have hl2 := (lnBounds_spec (by decide : 1 ≤ 42000) (by decide : 42000 < 2 ^ 81)).2
    have hf := div_le_div_of_nonneg_right (divFloorZ_le (a := (lnBounds (42000 - B)).1 - (lnBounds 42000).2) (b := 2) (by decide)) scale_pos.le
    push_cast at hf
    have heq : (((lnBounds (42000 - B)).1 : ℝ) - ((lnBounds 42000).2 : ℝ)) / 2 / (SCALE : ℝ) =
        (1 / 2 : ℝ) * ((((lnBounds (42000 - B)).1 : ℝ) / (SCALE : ℝ)) - (((lnBounds 42000).2 : ℝ) / (SCALE : ℝ))) := by ring
    linarith
  have hlin_ge :
      let inner_lo := divFloorZ LN4_LO_Z 3 - LN32_HI_Z - divCeilZ (SCALE : ℤ) (A - 1)
      ((divFloorZ (2 * inner_lo) 3 : ℤ) : ℝ) / (SCALE : ℝ) ≤
      (2 / 3 : ℝ) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1)) := by
    intro inner_lo
    have hinv : 1 / ((i : ℝ) - 1) ≤ (divCeilZ (SCALE : ℤ) (A - 1) : ℝ) / (SCALE : ℝ) := by
      have h1 : 1 / ((i : ℝ) - 1) ≤ 1 / ((A : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have hc := div_le_div_of_nonneg_right (le_divCeilZ (a := (SCALE : ℤ)) (b := A - 1) (by omega)) scale_pos.le
      push_cast at hc
      rw [hsubA] at hc
      have hA1 : (A : ℝ) - 1 ≠ 0 := by linarith
      have heq : (SCALE : ℝ) / ((A : ℝ) - 1) / (SCALE : ℝ) = 1 / ((A : ℝ) - 1) := by
        field_simp [ne_of_gt scale_pos, hA1]
      linarith
    have h4div : (divFloorZ LN4_LO_Z 3 : ℝ) / (SCALE : ℝ) ≤ Real.log 4 / 3 := by
      have hf := div_le_div_of_nonneg_right (divFloorZ_le (a := LN4_LO_Z) (b := 3) (by decide)) scale_pos.le
      push_cast at hf
      have heq : (LN4_LO_Z : ℝ) / 3 / (SCALE : ℝ) = ((LN4_LO_Z : ℝ) / (SCALE : ℝ)) / 3 := by ring
      linarith
    have hinner : (inner_lo : ℝ) / (SCALE : ℝ) ≤ Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1) := by
      simp only [inner_lo, Int.cast_sub, sub_div]
      linarith
    have hf2 := div_le_div_of_nonneg_right (divFloorZ_le (a := 2 * inner_lo) (b := 3) (by decide)) scale_pos.le
    push_cast at hf2
    have heq : 2 * (inner_lo : ℝ) / 3 / (SCALE : ℝ) = (2 / 3 : ℝ) * ((inner_lo : ℝ) / (SCALE : ℝ)) := by ring
    linarith
  set c_lo := divFloorZ ((lnBounds (42000 - B)).1 - (lnBounds 42000).2) 2 +
      divFloorZ (2 * (divFloorZ LN4_LO_Z 3 - LN32_HI_Z - divCeilZ (SCALE : ℤ) (A - 1))) 3
  have hc_term : (((if 0 ≤ c_lo then c_lo * (A : ℤ) else c_lo * (B : ℤ)) : ℤ) : ℝ) / (SCALE : ℝ) ≤
      (i : ℝ) * ((1 / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) +
        (2 / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1))) := by
    have hsum : (c_lo : ℝ) / (SCALE : ℝ) ≤
        (1 / 2) * Real.log (1 - ((i : ℝ) - 1) / (n : ℝ)) +
        (2 / 3) * (Real.log 4 / 3 - Real.log (3 / 2) - 1 / ((i : ℝ) - 1)) := by
      simp only [c_lo, Int.cast_add, add_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg i)
    split_ifs with h0
    · have h0r : (0 : ℝ) ≤ (c_lo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast h0) scale_pos.le
      have h1 : (A : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) ≤ (i : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_right hAi_r h0r
      push_cast
      have heq : (c_lo : ℝ) * (A : ℝ) / (SCALE : ℝ) = (A : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) := by ring
      linarith
    · push Not at h0
      have h0r : (c_lo : ℝ) / (SCALE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0.le) scale_pos.le
      have h1 : (B : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) ≤ (i : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) := by nlinarith
      push_cast
      have heq : (c_lo : ℝ) * (B : ℝ) / (SCALE : ℝ) = (B : ℝ) * ((c_lo : ℝ) / (SCALE : ℝ)) := by ring
      linarith
  have hlogA_term : (((A : ℝ) - 1) / 3) * Real.log (n : ℝ) -
      (divCeilZ (((A - 1 : ℕ) : ℤ) * (lnBounds A).2) 3 : ℝ) / (SCALE : ℝ) ≤
      (((A : ℝ) - 1) / 3) * Real.log ((n : ℝ) / (A : ℝ)) := by
    have hdiv : Real.log ((n : ℝ) / (A : ℝ)) = Real.log (n : ℝ) - Real.log (A : ℝ) :=
      Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (by exact_mod_cast (by omega : A ≠ 0))
    have hlnA := (lnBounds_spec (by omega : 1 ≤ A) (lt_trans (by omega : A < 1800) (by decide))).2
    have hc := div_le_div_of_nonneg_right (le_divCeilZ (a := ((A - 1 : ℕ) : ℤ) * (lnBounds A).2) (b := 3) (by decide)) scale_pos.le
    push_cast at hc; rw [hsubA] at hc
    have heq : ((A : ℝ) - 1) * ((lnBounds A).2 : ℝ) / 3 / (SCALE : ℝ) =
        (((A : ℝ) - 1) / 3) * (((lnBounds A).2 : ℝ) / (SCALE : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hlnA (show (0 : ℝ) ≤ ((A : ℝ) - 1) / 3 by linarith)
    rw [hdiv]; linarith
  have hblk_eq : (blockConstScaledLo A B 42000 : ℝ) / (SCALE : ℝ) =
      (((if 0 ≤ c_lo then c_lo * (A : ℤ) else c_lo * (B : ℤ)) : ℤ) : ℝ) / (SCALE : ℝ) +
      (rLbScaledLo A : ℝ) / (SCALE : ℝ) -
      (divCeilZ (((A - 1 : ℕ) : ℤ) * (lnBounds A).2) 3 : ℝ) / (SCALE : ℝ) := by
    unfold blockConstScaledLo
    dsimp only
    simp only [Int.cast_sub, Int.cast_add, sub_div, add_div]
    rfl
  rw [hblk_eq]
  linarith

private lemma block_rhs_ub {n i j B : ℕ}
    (hce : IsCounterexampleAt (i + 1) n i j) (hi20 : 20 ≤ i) (hiB : i ≤ B) :
    let L := 2 * i / 3
    let E := 3 * L - (i - 1)
    let LB := 2 * B / 3
    (1 / (E : ℝ)) *
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
        (psiP p n i j L L E : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
        ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) := by
  intro L E LB
  rcases hce with ⟨hi1, hij, hjn, _⟩
  have hres := residue_bounds_mod3 (by omega : 4 ≤ i)
  have hE_pos : 0 < E := hres.1
  have hE_rpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hLi : L < i := hres.2.1
  have hL_le_LB : L ≤ LB := by dsimp only [L, LB]; omega
  rw [Finset.mul_sum]
  have hstep1 :
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
        (1 / (E : ℝ)) * ((psiP p n i j L L E : ℝ) * Real.log (p : ℝ)) ≤
      ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime,
        ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hpsi_le : (psiP p n i j L L E : ℝ) ≤
        (E : ℝ) * ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) := by
      split_ifs with hgt
      · have hE_eq : 2 * L + L - (i - 1) = E := by dsimp only [E]; omega
        have hann := L3_2_psiP_le_of_level1_annihilation hp.2 hi1 hij hjn hLi hLi (by omega) (by omega) (by omega)
        dsimp only at hann
        rw [hE_eq] at hann
        exact_mod_cast hann
      · exact_mod_cast psiP_le_E_mul_log (i := i) (j := j) (La := L) (Lb := L) (E := E) hp.2 (by omega)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpsi_le hlogp_nn) (show (0 : ℝ) ≤ 1 / (E : ℝ) by positivity)
    have heq : (1 / (E : ℝ)) * (((E : ℝ) * ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ)) * Real.log (p : ℝ)) =
        ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) := by
      field_simp [ne_of_gt hE_rpos]
    linarith
  refine le_trans hstep1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp _
    rw [Finset.mem_filter] at hp
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))

private theorem block_cert_sound {A B b : ℕ} {grid : List ℕ}
    (hchk : checkBlockCert A B b grid = true) :
    ∀ n i j : ℕ, A ≤ i → i ≤ B → 42000 ≤ n → ¬ IsCounterexampleAt (i + 1) n i j := by
  unfold checkBlockCert at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hA20, hAB, hB1799, hb80, hN0_na, hslope⟩, hhead⟩, hlast⟩, hasymp⟩, hgrid⟩
  set LB := 2 * B / 3
  set piB : ℕ := sumChunksNat (fun e => if e.1 ≤ B then 1 else 0) pltChunks
  set savLo : ℤ := sumChunksInt (fun e => if e.1 ≤ B then (if LB < e.1 then e.2.1 else 0) else 0) pltChunks
  set constLo := blockConstScaledLo A B 42000
  have hA_r : (20 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA20
  have hsubA : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A)]; simp
  have h3scale_pos : (0 : ℝ) < 3 * (SCALE : ℝ) := mul_pos (by norm_num) scale_pos
  have hle_iff : ∀ e : ℕ × ℤ × ℤ, decide (e.1 ≤ B) = decide (e.1 < B + 1) := by
    intro e; apply decide_eq_decide.mpr; omega
  have hpiB_eq : piB = ((Finset.range (B + 1)).filter Nat.Prime).card := by
    rw [card_primes_lt_eq_rangeValid pltAll_valid (by omega : B + 1 ≤ 1800)]
    dsimp only [piB]
    rw [sumChunksNat_eq_sum]
    have h1 : (pltAll.map (fun e => if e.1 ≤ B then 1 else 0)).sum =
        ((pltAll.filter (fun e => decide (e.1 < B + 1))).map (fun _ => 1)).sum := by
      rw [← sum_map_ite_eq_filter_nat (fun e : ℕ × ℤ × ℤ => decide (e.1 < B + 1)) (fun _ => 1) pltAll]
      congr 1; apply List.map_congr_left; intro e _; rw [← hle_iff e]; simp
    have h2 : ((pltAll.filter (fun e => decide (e.1 < B + 1))).map (fun _ => 1)).sum =
        (pltAll.filter (fun e => decide (e.1 < B + 1))).length := by simp
    change (pltAll.map (fun e => if e.1 ≤ B then 1 else 0)).sum = _
    rw [h1, h2]
  have hsav_le : (savLo : ℝ) / (SCALE : ℝ) ≤
      ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, if LB < p then Real.log (p : ℝ) else 0 := by
    rw [sum_primes_lt_eq_rangeValid pltAll_valid (by omega : B + 1 ≤ 1800)]
    have hsav_eq : savLo =
        ((pltAll.filter (fun e => decide (e.1 < B + 1))).map
          (fun e => if LB < e.1 then e.2.1 else 0)).sum := by
      dsimp only [savLo]
      rw [sumChunksInt_eq_sum]
      change (pltAll.map (fun e => if e.1 ≤ B then (if LB < e.1 then e.2.1 else 0) else 0)).sum = _
      rw [← sum_map_ite_eq_filter_int (fun e : ℕ × ℤ × ℤ => decide (e.1 < B + 1)) (fun e => if LB < e.1 then e.2.1 else 0) pltAll]
      congr 1; apply List.map_congr_left; intro e _; rw [← hle_iff e]; simp
    rw [hsav_eq]
    have hlist_le : ∀ (xs : List (ℕ × ℤ × ℤ)),
        (∀ e ∈ xs, (e.2.1 : ℝ) / (SCALE : ℝ) ≤ Real.log (e.1 : ℝ)) →
        (((xs.map (fun e => if LB < e.1 then e.2.1 else 0)).sum : ℤ) : ℝ) / (SCALE : ℝ) ≤
          (xs.map (fun e => if LB < e.1 then Real.log (e.1 : ℝ) else 0)).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hv
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have h1 := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
        have h0 : ((if LB < x.1 then x.2.1 else 0 : ℤ) : ℝ) / (SCALE : ℝ) ≤
            if LB < x.1 then Real.log (x.1 : ℝ) else 0 := by
          split_ifs
          · exact hv x List.mem_cons_self
          · simp
        linarith
    exact hlist_le _ (fun e he => (pltAll_valid.2.1 e (List.mem_filter.mp he).1).2.2.2.1)
  intro n i j hAi hiB hn42k hce
  have hlhs := block_lhs_lb hce hA20 hAi hiB hB1799 hn42k
  have hrhs := block_rhs_ub hce (by omega) hiB
  have hlt : (((A : ℝ) - 1) / 3) * Real.log (n : ℝ) + (constLo : ℝ) / (SCALE : ℝ) <
      ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
        ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) :=
    lt_of_lt_of_le hlhs hrhs
  by_cases hna : 2 ^ b ≤ n
  · -- Asymptotic regime: n ≥ 2^b
    have hrhs_asymp :
        ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
          ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (piB : ℝ) * Real.log (n : ℝ) - (savLo : ℝ) / (SCALE : ℝ) := by
      have hterm :
          ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
            ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
            (Real.log (n : ℝ) - if LB < p then Real.log (p : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range] at hp
        have hpow_le : ((p ^ Nat.log p n : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self p (by omega : n ≠ 0)
        have hlog_pow : (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
          have h := Real.log_le_log (by exact_mod_cast pow_pos hp.2.pos _) hpow_le
          rwa [Nat.cast_pow, Real.log_pow] at h
        split_ifs with hgt
        · have hk1 : 1 ≤ Nat.log p n :=
            Nat.le_log_of_pow_le hp.2.one_lt (by simpa using (by omega : p ≤ n))
          rw [Nat.cast_sub hk1]; push_cast; linarith
        · linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hpiB_eq] at hterm
      linarith
    have hslope_pos : (0 : ℝ) < ((A : ℝ) - 1) / 3 - (piB : ℝ) := by
      have h1 : ((3 * piB : ℕ) : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast hslope
      rw [hsubA] at h1; push_cast at h1; linarith
    have hlog_ge : (b : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((2 ^ b : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hna)
      rw [Nat.cast_pow, Real.log_pow] at h1; push_cast at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hslope_pos.le
    have hln2 := ln2_bounds
    have hlo_t : (((A : ℝ) - 1) / 3) * ((b : ℝ) * ((LN2_LO : ℝ) / (SCALE : ℝ))) ≤
        (((A : ℝ) - 1) / 3) * ((b : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln2.1 (Nat.cast_nonneg b)) (by linarith)
    have hhi_t : (piB : ℝ) * ((b : ℝ) * Real.log 2) ≤
        (piB : ℝ) * ((b : ℝ) * ((LN2_HI : ℝ) / (SCALE : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln2.2 (Nat.cast_nonneg b)) (Nat.cast_nonneg piB)
    have hasymp_r : (3 * (piB : ℝ) * (b : ℝ) * (LN2_HI : ℝ) - 3 * (savLo : ℝ)) <
        ((A : ℝ) - 1) * (b : ℝ) * (LN2_LO : ℝ) + 3 * (constLo : ℝ) := by
      have h1 : ((3 * (piB : ℤ) * (b : ℤ) * LN2_HI - 3 * savLo : ℤ) : ℝ) <
          ((((A - 1 : ℕ) : ℤ) * (b : ℤ) * LN2_LO + 3 * constLo : ℤ) : ℝ) := by exact_mod_cast hasymp
      push_cast at h1; rw [hsubA] at h1; linarith
    have hdiv := div_lt_div_of_pos_right hasymp_r h3scale_pos
    have hL_eq : (3 * (piB : ℝ) * (b : ℝ) * (LN2_HI : ℝ) - 3 * (savLo : ℝ)) / (3 * (SCALE : ℝ)) =
        (piB : ℝ) * ((b : ℝ) * ((LN2_HI : ℝ) / (SCALE : ℝ))) - (savLo : ℝ) / (SCALE : ℝ) := by
      field_simp [ne_of_gt scale_pos]
    have hR_eq : (((A : ℝ) - 1) * (b : ℝ) * (LN2_LO : ℝ) + 3 * (constLo : ℝ)) / (3 * (SCALE : ℝ)) =
        (((A : ℝ) - 1) / 3) * ((b : ℝ) * ((LN2_LO : ℝ) / (SCALE : ℝ))) + (constLo : ℝ) / (SCALE : ℝ) := by
      field_simp [ne_of_gt scale_pos]
    linarith
  · -- Finite coarse-grid regime: 42000 ≤ n < 2^b
    push Not at hna
    obtain ⟨n1, n2, hmem, hn1, hn2⟩ := grid_interval_exists grid 42000 (2 ^ b) hhead hlast hn42k hna
    obtain ⟨hn12, hn2_le, hstep⟩ := checkBlockGrid_pair hgrid hmem
    have hln_n1_le : ((lnBounds n1).1 : ℝ) / (SCALE : ℝ) ≤ Real.log (n : ℝ) := by
      by_cases h0 : n1 = 0
      · subst h0; simp only [lnBounds, Nat.zero_le, ↓reduceIte, Int.cast_zero, zero_div]
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      · have h1 : 1 ≤ n1 := Nat.pos_of_ne_zero h0
        have h2 : n1 < 2 ^ 81 := by
          have : 2 ^ b < 2 ^ 81 := Nat.pow_lt_pow_right (by decide) (by omega)
          have hn2_nat : n2 ≤ 2 ^ b := by exact_mod_cast hn2_le
          omega
        exact le_trans (lnBounds_spec h1 h2).1 (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast hn1))
    have hrhs_grid :
        ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
          ((if LB < p then Nat.log p n - 1 else Nat.log p n : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (blockRhsScaledHi (n2 - 1) B : ℝ) / (SCALE : ℝ) := by
      rw [sum_primes_lt_eq_rangeValid pltAll_valid (by omega : B + 1 ≤ 1800)]
      have hm_eq : blockRhsScaledHi (n2 - 1) B =
          ((pltAll.filter (fun e => decide (e.1 < B + 1))).map
            (fun e => ((if LB < e.1 then floorLogP (n2 - 1) e.1 - 1 else floorLogP (n2 - 1) e.1 : ℕ) : ℤ) * e.2.2)).sum := by
        unfold blockRhsScaledHi
        rw [sumChunksInt_eq_sum]
        change (pltAll.map _).sum = _
        rw [← sum_map_ite_eq_filter_int (fun e : ℕ × ℤ × ℤ => decide (e.1 < B + 1))
          (fun e => ((if LB < e.1 then floorLogP (n2 - 1) e.1 - 1 else floorLogP (n2 - 1) e.1 : ℕ) : ℤ) * e.2.2) pltAll]
        congr 1; apply List.map_congr_left; intro e _; rw [← hle_iff e]; simp [LB]
      rw [hm_eq]
      have hn2_lt81 : n2 - 1 < 2 ^ 81 := by
        have : 2 ^ b < 2 ^ 81 := Nat.pow_lt_pow_right (by decide) (by omega)
        have hn2_nat : n2 ≤ 2 ^ b := by exact_mod_cast hn2_le
        omega
      have hlist_le : ∀ (xs : List (ℕ × ℤ × ℤ)),
          (∀ e ∈ xs, e.1.Prime ∧ Real.log (e.1 : ℝ) ≤ (e.2.2 : ℝ) / (SCALE : ℝ)) →
          (xs.map (fun e => ((if LB < e.1 then Nat.log e.1 n - 1 else Nat.log e.1 n : ℕ) : ℝ) * Real.log (e.1 : ℝ))).sum ≤
          (((xs.map (fun e => ((if LB < e.1 then floorLogP (n2 - 1) e.1 - 1 else floorLogP (n2 - 1) e.1 : ℕ) : ℤ) * e.2.2)).sum : ℤ) : ℝ) / (SCALE : ℝ) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x rest ih =>
          intro hv
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          have h1 := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
          obtain ⟨hxp, hxhi⟩ := hv x List.mem_cons_self
          have hfl : floorLogP (n2 - 1) x.1 = Nat.log x.1 (n2 - 1) :=
            floorLogP_eq_natLog hxp.one_lt (by omega) hn2_lt81
          have hlog_mono : Nat.log x.1 n ≤ Nat.log x.1 (n2 - 1) :=
            Nat.log_mono_right (by omega)
          have hmult_le : (if LB < x.1 then Nat.log x.1 n - 1 else Nat.log x.1 n) ≤
              (if LB < x.1 then floorLogP (n2 - 1) x.1 - 1 else floorLogP (n2 - 1) x.1) := by
            rw [hfl]; split_ifs <;> omega
          have hlogp_nn : 0 ≤ Real.log (x.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hxp.one_lt.le)
          have h0 : ((if LB < x.1 then Nat.log x.1 n - 1 else Nat.log x.1 n : ℕ) : ℝ) * Real.log (x.1 : ℝ) ≤
              ((((if LB < x.1 then floorLogP (n2 - 1) x.1 - 1 else floorLogP (n2 - 1) x.1 : ℕ) : ℤ) * x.2.2 : ℤ) : ℝ) / (SCALE : ℝ) := by
            rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
            exact mul_le_mul (by exact_mod_cast hmult_le) hxhi hlogp_nn (Nat.cast_nonneg _)
          linarith
      exact hlist_le _ (fun e he =>
        let hv := pltAll_valid.2.1 e (List.mem_filter.mp he).1
        ⟨hv.2.2.1, hv.2.2.2.2⟩)
    have hstep_r : 3 * (blockRhsScaledHi (n2 - 1) B : ℝ) <
        ((A : ℝ) - 1) * ((lnBounds n1).1 : ℝ) + 3 * (constLo : ℝ) := by
      have h1 : ((3 * blockRhsScaledHi (n2 - 1) B : ℤ) : ℝ) <
          ((((A - 1 : ℕ) : ℤ) * (lnBounds n1).1 + 3 * constLo : ℤ) : ℝ) := by exact_mod_cast hstep
      push_cast at h1; rw [hsubA] at h1; linarith
    have hdiv := div_lt_div_of_pos_right hstep_r h3scale_pos
    have hL_eq : (3 * (blockRhsScaledHi (n2 - 1) B : ℝ)) / (3 * (SCALE : ℝ)) =
        (blockRhsScaledHi (n2 - 1) B : ℝ) / (SCALE : ℝ) := by field_simp [ne_of_gt scale_pos]
    have hR_eq : (((A : ℝ) - 1) * ((lnBounds n1).1 : ℝ) + 3 * (constLo : ℝ)) / (3 * (SCALE : ℝ)) =
        (((A : ℝ) - 1) / 3) * (((lnBounds n1).1 : ℝ) / (SCALE : ℝ)) + (constLo : ℝ) / (SCALE : ℝ) := by
      field_simp [ne_of_gt scale_pos]
    have hmul := mul_le_mul_of_nonneg_left hln_n1_le (show (0 : ℝ) ≤ ((A : ℝ) - 1) / 3 by linarith)
    linarith

private lemma blk_0_ok : checkBlockCert 114 118 26 [42000, 50653, 68921, 103823, 205379, 389017, 912673, 1442897, 2825761, 12117361, 62742241, 67108864] = true := by decide
private lemma blk_1_ok : checkBlockCert 119 124 23 [42000, 59049, 103823, 226981, 571787, 1295029, 4782969, 8388608] = true := by decide
private lemma blk_2_ok : checkBlockCert 125 133 24 [42000, 50653, 68921, 103823, 205379, 493039, 1225043, 2476099, 12117361, 16777216] = true := by decide
private lemma blk_3_ok : checkBlockCert 134 145 23 [42000, 50653, 68921, 117649, 279841, 912673, 2248091, 8388608] = true := by decide
private lemma blk_4_ok : checkBlockCert 146 154 22 [42000, 50653, 78125, 148877, 390625, 1295029, 3442951, 4194304] = true := by decide
private lemma blk_5_ok : checkBlockCert 155 162 22 [42000, 50653, 78125, 161051, 571787, 2248091, 4194304] = true := by decide
private lemma blk_6_ok : checkBlockCert 163 166 21 [42000, 50653, 79507, 205379, 923521, 2097152] = true := by decide
private lemma blk_7_ok : checkBlockCert 167 169 21 [42000, 59049, 130321, 493039, 2097152] = true := by decide
private lemma blk_8_ok : checkBlockCert 170 172 20 [42000, 59049, 130321, 524288, 1048576] = true := by decide
private lemma blk_9_ok : checkBlockCert 173 178 20 [42000, 59049, 130321, 531441, 1048576] = true := by decide
private lemma blk_10_ok : checkBlockCert 179 190 21 [42000, 50653, 79507, 226981, 1225043, 2097152] = true := by decide
private lemma blk_11_ok : checkBlockCert 191 196 20 [42000, 65536, 177147, 1048576] = true := by decide
private lemma blk_12_ok : checkBlockCert 197 198 20 [42000, 59049, 131072, 707281, 1048576] = true := by decide
private lemma blk_13_ok : checkBlockCert 199 205 20 [42000, 50653, 79507, 279841, 1048576] = true := by decide
private lemma blk_14_ok : checkBlockCert 206 223 21 [42000, 44521, 49729, 50653, 59049, 83521, 226981, 1295029, 2097152] = true := by decide
private lemma blk_15_ok : checkBlockCert 224 240 21 [42000, 50653, 54289, 57121, 59049, 68921, 103823, 300763, 2048383, 2097152] = true := by decide
private lemma blk_16_ok : checkBlockCert 241 262 21 [42000, 52441, 58081, 65536, 68921, 79507, 130321, 493039, 2097152] = true := by decide
private lemma blk_17_ok : checkBlockCert 263 286 21 [42000, 63001, 76729, 80089, 83521, 103823, 226981, 1295029, 2097152] = true := by decide
private lemma blk_18_ok : checkBlockCert 287 334 22 [42000, 66049, 80089, 94249, 100489, 109561, 130321, 226981, 1030301, 4194304] = true := by decide
private lemma blk_19_ok : checkBlockCert 335 396 22 [42000, 72361, 100489, 124609, 143641, 151321, 161051, 205379, 493039, 3418801, 4194304] = true := by decide
private lemma blk_20_ok : checkBlockCert 397 486 23 [42000, 78961, 130321, 177241, 208849, 218089, 229441, 279841, 571787, 3442951, 8388608] = true := by decide
private lemma blk_21_ok : checkBlockCert 487 628 24 [42000, 96721, 187489, 279841, 357911, 383161, 493039, 1225043, 11697083, 16777216] = true := by decide
private lemma blk_22_ok : checkBlockCert 629 858 25 [42000, 97969, 218089, 383161, 546121, 657721, 704969, 734449, 912673, 2048383, 18191447, 33554432] = true := by decide
private lemma blk_23_ok : checkBlockCert 859 1240 26 [42000, 85849, 229441, 552049, 966289, 1247689, 1423249, 1510441, 1530169, 1771561, 3418801, 25153757, 67108864] = true := by decide
private lemma blk_24_ok : checkBlockCert 1241 1799 25 [42000, 78961, 271441, 994009, 2217121, 3418801, 22665187, 33554432] = true := by decide

/-! ## Part 4: Slim 80-Profile Three-Way Legendre Closure (`i = 29` and `35 ≤ i ≤ 113`) via O(1) `max(k, K_lin)` Bound -/

/-- Uniform O(1) upper bound on `phiP` for ALL `k : ℕ`, combining `L3_3_phiP_linear` and `phiP_mono`! -/
private lemma L3_3_phiP_all_k {i Lb E M K_lin : ℕ} {B_ub : ℕ → ℤ} {C_const : Option ℤ} {B_star : ℤ}
    (hi : 1 ≤ i) (hMK : M ≤ K_lin)
    (hC_lin : ∀ c, C_const = some c → c ≤ B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ))
    (hB_lin : ∀ x < i, B_ub x + (sPlus i Lb E x : ℤ) * ((K_lin - M : ℕ) : ℤ) ≤
      B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ)) (k : ℕ) :
    phiP i Lb E M B_ub C_const k ≤ (E : ℤ) * ((max k K_lin : ℕ) : ℤ) - ((E : ℤ) * (M : ℤ) - B_star) :=
  le_trans (phiP_mono i Lb E M hi B_ub C_const (le_max_left k K_lin))
    (L3_3_phiP_linear hi hMK hC_lin hB_lin (max k K_lin) (le_max_right k K_lin))

/-- Exact closed-form level sum `∑_{r=1}^6 deltaQ` for verifying `i = 29, p = 2, M = 6, Q = 64`. -/
private def deltaQClosed (i La Lb E q x y : ℕ) : ℤ :=
  (if x % q < i % q then (E : ℤ) else 0) -
  (fClosed La q (y % q) : ℤ) -
  (fClosed La q (modSub x y q) : ℤ) -
  (gClosed Lb q (modSub x i q) : ℤ)

private lemma deltaQ_eq_deltaQClosed {i La Lb E q x y : ℕ} (hq : 0 < q) :
    deltaQ i La Lb E q x y = deltaQClosed i La Lb E q x y := by
  unfold deltaQ deltaQClosed
  rw [fInd_eq_closed La q (y % q) hq (Nat.mod_lt y hq),
      fInd_eq_closed La q (modSub x y q) hq (modSub_lt hq),
      gInd_eq_closed Lb q (modSub x i q) hq (modSub_lt hq)]

private def exactSum6 (i La Lb E p x y : ℕ) : ℤ :=
  deltaQClosed i La Lb E p x y +
  deltaQClosed i La Lb E (p ^ 2) x y +
  deltaQClosed i La Lb E (p ^ 3) x y +
  deltaQClosed i La Lb E (p ^ 4) x y +
  deltaQClosed i La Lb E (p ^ 5) x y +
  deltaQClosed i La Lb E (p ^ 6) x y

private lemma sum_deltaQ_6_eq_exactSum6 {i La Lb E p x y : ℕ} (hp : 0 < p) :
    (∑ r ∈ Finset.Icc 1 6, deltaQ i La Lb E (p ^ r) x y) = exactSum6 i La Lb E p x y := by
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, pow_one]
  unfold exactSum6
  rw [deltaQ_eq_deltaQClosed hp,
      deltaQ_eq_deltaQClosed (pow_pos hp 2),
      deltaQ_eq_deltaQClosed (pow_pos hp 3),
      deltaQ_eq_deltaQClosed (pow_pos hp 4),
      deltaQ_eq_deltaQClosed (pow_pos hp 5),
      deltaQ_eq_deltaQClosed (pow_pos hp 6)]
  ring

private def checkJoint29Rows (bList : List ℤ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, x =>
      let bnd : ℤ := if x < 29 then bList.getD x 0 else 75
      checkBinAux (fun y => decide (exactSum6 29 20 18 30 2 x y ≤ bnd)) 6 0 64 &&
      checkJoint29Rows bList fuel (x + 1)

private lemma checkJoint29Rows_sound (bList : List ℤ) :
    ∀ (fuel start : ℕ), checkJoint29Rows bList fuel start = true →
      ∀ x, start ≤ x → x < start + fuel → ∀ y < 64,
        (∑ r ∈ Finset.Icc 1 6, deltaQ 29 20 18 30 (2 ^ r) x y) ≤
          if x < 29 then bList.getD x 0 else 75 := by
  intro fuel
  induction fuel with
  | zero => intro start _ x h1 h2; omega
  | succ fuel ih =>
    intro start hchk x h1 h2 y hy
    unfold checkJoint29Rows at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hx : x = start
    · subst hx
      rw [sum_deltaQ_6_eq_exactSum6 (by decide)]
      exact of_decide_eq_true (checkBinAux_sound _ 6 0 64 (by decide) hchk.1 y (by omega) hy)
    · exact ih (start + 1) hchk.2 x (by omega) (by omega) y hy

private def joint29_B : List ℤ := [(102 : ℤ), (60 : ℤ), (93 : ℤ), (45 : ℤ), (105 : ℤ), (51 : ℤ), (83 : ℤ), (12 : ℤ), (104 : ℤ), (63 : ℤ), (96 : ℤ), (42 : ℤ), (99 : ℤ), (31 : ℤ), (61 : ℤ), (-20 : ℤ), (99 : ℤ), (55 : ℤ), (85 : ℤ), (32 : ℤ), (90 : ℤ), (34 : ℤ), (64 : ℤ), (-6 : ℤ), (83 : ℤ), (39 : ℤ), (69 : ℤ), (15 : ℤ), (72 : ℤ)]
private lemma joint29_c0 : checkJoint29Rows joint29_B 8 0 = true := by decide
private lemma joint29_c1 : checkJoint29Rows joint29_B 8 8 = true := by decide
private lemma joint29_c2 : checkJoint29Rows joint29_B 8 16 = true := by decide
private lemma joint29_c3 : checkJoint29Rows joint29_B 8 24 = true := by decide
private lemma joint29_c4 : checkJoint29Rows joint29_B 8 32 = true := by decide
private lemma joint29_c5 : checkJoint29Rows joint29_B 8 40 = true := by decide
private lemma joint29_c6 : checkJoint29Rows joint29_B 8 48 = true := by decide
private lemma joint29_c7 : checkJoint29Rows joint29_B 8 56 = true := by decide

private lemma joint29_valid :
    (∀ x < 29, ∀ y < 2 ^ 6, (∑ r ∈ Finset.Icc 1 6, deltaQ 29 20 18 30 (2 ^ r) x y) ≤ joint29_B.getD x 0) ∧
    (∀ x, 29 ≤ x → x < 2 ^ 6 → ∀ y < 2 ^ 6, (∑ r ∈ Finset.Icc 1 6, deltaQ 29 20 18 30 (2 ^ r) x y) ≤ 75) := by
  have hall : ∀ x < 64, ∀ y < 64,
      (∑ r ∈ Finset.Icc 1 6, deltaQ 29 20 18 30 (2 ^ r) x y) ≤ if x < 29 then joint29_B.getD x 0 else 75 := by
    intro x hx y hy
    if h0 : x < 8 then exact checkJoint29Rows_sound joint29_B 8 0 joint29_c0 x (by omega) h0 y hy
    else if h1 : x < 16 then exact checkJoint29Rows_sound joint29_B 8 8 joint29_c1 x (by omega) h1 y hy
    else if h2 : x < 24 then exact checkJoint29Rows_sound joint29_B 8 16 joint29_c2 x (by omega) h2 y hy
    else if h3 : x < 32 then exact checkJoint29Rows_sound joint29_B 8 24 joint29_c3 x (by omega) h3 y hy
    else if h4 : x < 40 then exact checkJoint29Rows_sound joint29_B 8 32 joint29_c4 x (by omega) h4 y hy
    else if h5 : x < 48 then exact checkJoint29Rows_sound joint29_B 8 40 joint29_c5 x (by omega) h5 y hy
    else if h6 : x < 56 then exact checkJoint29Rows_sound joint29_B 8 48 joint29_c6 x (by omega) h6 y hy
    else exact checkJoint29Rows_sound joint29_B 8 56 joint29_c7 x (by omega) hx y hy
  refine ⟨fun x hx y hy => ?_, fun x h1 h2 y hy => ?_⟩
  · simpa [hx] using hall x (by omega) y hy
  · have hnot : ¬ (x < 29) := by omega
    simpa [hnot] using hall x h2 y hy

private def lookupLvl (p : ℕ) : List (ℕ × ℕ × ℤ × ℕ × Option ℤ) → Option (ℕ × ℤ × ℕ × Option ℤ)
  | [] => none
  | (q, M, B_star, K_lin, C_const) :: rest =>
      if p == q then some (M, B_star, K_lin, C_const) else lookupLvl p rest

/-- Validate a single prime entry ONCE via `checkBinAux` (depth ≤ 7, zero `maxRecDepth`!). -/
private def checkOnePrime (i La Lb E na : ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) (e : ℕ × ℤ × ℤ) : Bool :=
  let p := e.1
  if max La Lb < p then
    decide (p ≤ i ∧ 1 ≤ floorLogP na p)
  else if useJoint29 && p == 2 then
    decide (i = 29 ∧ La = 20 ∧ Lb = 18 ∧ E = 30 ∧ 6 ≤ floorLogP na 2 ∧ (75 : ℤ) ≤ 105) &&
    checkBinAux (fun x => decide (joint29_B.getD x 0 ≤ 105)) 6 0 29
  else
    match lookupLvl p lvlMeta with
    | none => true
    | some (M, B_star, K_lin, C_const) =>
        let Q := p ^ M
        let rhs := B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ)
        let okBasic := decide (1 ≤ M ∧ i ≤ Q ∧ M ≤ K_lin ∧ K_lin ≤ floorLogP na p ∧ p ^ (M - 1) ≤ 128)
        let okC :=
          if i < Q then
            match C_const with
            | none => false
            | some c =>
                checkBinAux (fun x0 => decide (levelSumUb i La Lb E p (M - 1) x0 ≤ c)) 7 0 (p ^ (M - 1)) &&
                decide (c ≤ rhs)
          else
            match C_const with
            | none => true
            | some c => decide (c ≤ rhs)
        let okB := checkBinAux (fun x =>
          decide (levelSumUb i La Lb E p M x + (sPlus i Lb E x : ℤ) * ((K_lin - M : ℕ) : ℤ) ≤ rhs)) 7 0 i
        okBasic && okC && okB

/-- Pure O(1) upper bound on `psiP * log p` at `n` (zero `levelSumUb`, zero list scans!). -/
private def evalPrimeO1Hi (La Lb E n : ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) (e : ℕ × ℤ × ℤ) : ℤ :=
  let p := e.1; let lo := e.2.1; let hi := e.2.2
  let k := floorLogP n p
  let v : ℤ :=
    if max La Lb < p then (E : ℤ) * ((k - 1 : ℕ) : ℤ)
    else if useJoint29 && p == 2 then (30 : ℤ) * ((max k 6 : ℕ) : ℤ) - ((30 : ℤ) * 6 - 105)
    else match lookupLvl p lvlMeta with
      | none => (E : ℤ) * (k : ℤ)
      | some (M, B_star, K_lin, _) => (E : ℤ) * ((max k K_lin : ℕ) : ℤ) - ((E : ℤ) * (M : ℤ) - B_star)
  v * (if 0 ≤ v then hi else lo)

/-- Pure O(1) lower bound on asymptotic savings `saved_p * log p`. -/
private def evalPrimeSavLo (La Lb E : ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) (e : ℕ × ℤ × ℤ) : ℤ :=
  let p := e.1; let lo := e.2.1; let hi := e.2.2
  let sv : ℤ :=
    if max La Lb < p then (E : ℤ)
    else if useJoint29 && p == 2 then (30 : ℤ) * 6 - 105
    else match lookupLvl p lvlMeta with
      | none => 0
      | some (M, B_star, _, _) => (E : ℤ) * (M : ℤ) - B_star
  sv * (if 0 ≤ sv then lo else hi)

private def seat3HLo (i E Pn : ℕ) (cLogLo : ℤ) (n : ℕ) : ℤ :=
  let ln_n_lo := (lnBounds n).1
  let err_hi := divCeilZ ((SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (2 * (n - i + 1))
  (((E * i : ℕ) : ℤ) - (Pn : ℤ)) * ln_n_lo - err_hi + cLogLo

private def seat3RhsHi (B La Lb E n : ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) : ℤ :=
  (pltLt114.filter (fun e => decide (e.1 < B))).foldl
    (fun acc e => acc + evalPrimeO1Hi La Lb E n lvlMeta useJoint29 e) 0

private def checkSeat3Grid (i B La Lb E Pn : ℕ) (cLogLo : ℤ) (na : ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) : List ℕ → Bool
  | [] => false
  | [_] => true
  | n1 :: n2 :: rest =>
      decide (n1 < n2 ∧ n2 ≤ na ∧ i < n1) &&
      decide (seat3RhsHi B La Lb E (n2 - 1) lvlMeta useJoint29 < seat3HLo i E Pn cLogLo n1) &&
      checkSeat3Grid i B La Lb E Pn cLogLo na lvlMeta useJoint29 (n2 :: rest)

private def checkSeat3Cert (i B La Lb N_cert b : ℕ) (grid : List ℕ)
    (lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)) (useJoint29 : Bool) : Bool :=
  let E := 2 * La + Lb - (i - 1)
  let Sa := La * (La + 1) / 2
  let Sb := Lb * (Lb + 1) / 2
  let Pn := 2 * Sa + Sb
  let ps := pltLt114.filter (fun e => decide (e.1 < B))
  let piB := ps.length
  let na := 2 ^ b
  let savLo := ps.foldl (fun acc e => acc + evalPrimeSavLo La Lb E lvlMeta useJoint29 e) 0
  let cLogLo := (2 * (Sa : ℤ)) * LN2_LO + 2 * (getFacSup La).2.2 + (getFacSup Lb).2.2 -
      (E : ℤ) * (getFacSup i).2.1
  let errAsymp := divCeilZ ((SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (2 * (na - i + 1))
  decide (3 ≤ i ∧ i ≤ 113 ∧ i ≤ B ∧ B ≤ i + 1 ∧ B ≤ 114 ∧ 1 ≤ La ∧ La < i ∧ 1 ≤ Lb ∧ Lb < i ∧
      2 * La + Lb ≥ i ∧ b ≤ 80 ∧ 2 * i + 2 ≤ N_cert ∧ N_cert < na ∧ Pn + E * piB < E * i) &&
  (grid.head? == some N_cert) && (grid.getLast? == some na) &&
  ps.all (checkOnePrime i La Lb E na lvlMeta useJoint29) &&
  decide ((E : ℤ) * (piB : ℤ) * (b : ℤ) * LN2_HI - savLo <
    (((E * i : ℕ) : ℤ) - (Pn : ℤ)) * (b : ℤ) * LN2_LO - errAsymp + cLogLo) &&
  checkSeat3Grid i B La Lb E Pn cLogLo na lvlMeta useJoint29 grid

private lemma checkOnePrime_sound {i La Lb E na : ℕ}
    {lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)} {useJoint29 : Bool} {e : ℕ × ℤ × ℤ}
    (hchk : checkOnePrime i La Lb E na lvlMeta useJoint29 e = true)
    (he : e.1.Prime ∧ (e.2.1 : ℝ) / (SCALE : ℝ) ≤ Real.log (e.1 : ℝ) ∧
          Real.log (e.1 : ℝ) ≤ (e.2.2 : ℝ) / (SCALE : ℝ))
    (hE_eq : E = 2 * La + Lb - (i - 1)) (hLa : La < i) (hLb : Lb < i)
    (hi : 1 ≤ i) (hi128 : i ≤ 128) (hna1 : 1 ≤ na) (hna81 : na < 2 ^ 81) :
    ∀ n j, i < j → j ≤ n / 2 →
      (∀ n2, n ≤ n2 → n2 < 2 ^ 81 →
        (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ) ≤
          (evalPrimeO1Hi La Lb E n2 lvlMeta useJoint29 e : ℝ) / (SCALE : ℝ)) ∧
      (na ≤ n →
        (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ) ≤
          (E : ℝ) * Real.log (n : ℝ) - (evalPrimeSavLo La Lb E lvlMeta useJoint29 e : ℝ) / (SCALE : ℝ)) := by
  have hmul_hi : ∀ (v : ℤ), (v : ℝ) * Real.log (e.1 : ℝ) ≤
      ((v * (if 0 ≤ v then e.2.2 else e.2.1) : ℤ) : ℝ) / (SCALE : ℝ) := by
    intro v
    rw [Int.cast_mul, mul_div_assoc]
    split_ifs with hv
    · exact mul_le_mul_of_nonneg_left he.2.2 (by exact_mod_cast hv)
    · push Not at hv
      have hvr : (v : ℝ) ≤ 0 := by exact_mod_cast hv.le
      nlinarith [he.2.1]
  have hmul_lo : ∀ (v : ℤ), ((v * (if 0 ≤ v then e.2.1 else e.2.2) : ℤ) : ℝ) / (SCALE : ℝ) ≤
      (v : ℝ) * Real.log (e.1 : ℝ) := by
    intro v
    rw [Int.cast_mul, mul_div_assoc]
    split_ifs with hv
    · exact mul_le_mul_of_nonneg_left he.2.1 (by exact_mod_cast hv)
    · push Not at hv
      have hvr : (v : ℝ) ≤ 0 := by exact_mod_cast hv.le
      nlinarith [he.2.2]
  have hlogp_nn : 0 ≤ Real.log (e.1 : ℝ) := Real.log_nonneg (by exact_mod_cast he.1.one_lt.le)
  have hfl_na : floorLogP na e.1 = Nat.log e.1 na := floorLogP_eq_natLog he.1.one_lt hna1 hna81
  intro n j hij hjn
  have hlog_pow : (Nat.log e.1 n : ℝ) * Real.log (e.1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow_le : ((e.1 ^ Nat.log e.1 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self e.1 (by omega : n ≠ 0)
    have h := Real.log_le_log (by exact_mod_cast pow_pos he.1.pos _) hpow_le
    rwa [Nat.cast_pow, Real.log_pow] at h
  unfold checkOnePrime at hchk
  unfold evalPrimeO1Hi evalPrimeSavLo
  dsimp only at hchk ⊢
  by_cases hmax : max La Lb < e.1
  · -- Case 1: Level-1 Annihilation
    simp only [hmax, ↓reduceIte, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨hpi, hk1_na⟩
    have hann : psiP e.1 n i j La Lb E ≤ (E : ℤ) * ((Nat.log e.1 n - 1 : ℕ) : ℤ) := by
      rw [hE_eq]
      exact L3_2_psiP_le_of_level1_annihilation he.1 hi hij hjn hLa hLb
        (lt_of_le_of_lt (le_max_left _ _) hmax) (lt_of_le_of_lt (le_max_right _ _) hmax) hpi
    constructor
    · intro n2 hn2 hn2_81
      have hfl2 : floorLogP n2 e.1 = Nat.log e.1 n2 := floorLogP_eq_natLog he.1.one_lt (by omega) hn2_81
      have hmono : Nat.log e.1 n ≤ Nat.log e.1 n2 := Nat.log_mono_right hn2
      have hle : psiP e.1 n i j La Lb E ≤ (E : ℤ) * ((floorLogP n2 e.1 - 1 : ℕ) : ℤ) := by
        rw [hfl2]; exact le_trans hann (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right hmono 1) (Int.natCast_nonneg E))
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogp_nn) (hmul_hi _)
    · intro hna_n
      have hk1 : 1 ≤ Nat.log e.1 n := le_trans (by rwa [hfl_na] at hk1_na) (Nat.log_mono_right hna_n)
      have hpsi_r : (psiP e.1 n i j La Lb E : ℝ) ≤ (E : ℝ) * ((Nat.log e.1 n : ℝ) - 1) := by
        have h1 : (psiP e.1 n i j La Lb E : ℝ) ≤ (E : ℝ) * ((Nat.log e.1 n - 1 : ℕ) : ℝ) := by exact_mod_cast hann
        rwa [Nat.cast_sub hk1, Nat.cast_one] at h1
      have h1 := mul_le_mul_of_nonneg_right hpsi_r hlogp_nn
      have h2 := mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg E)
      have h3 := hmul_lo (E : ℤ)
      rw [Int.cast_natCast] at h3; linarith
  · simp only [hmax, ↓reduceIte] at hchk ⊢
    by_cases hjoint : (useJoint29 && e.1 == 2) = true
    · -- Case 2: Joint29 (`i = 29, La = 20, Lb = 18, E = 30, p = 2, M = 6`)
      simp only [hjoint, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
      rcases hchk with ⟨⟨rfl, rfl, rfl, rfl, hk6_na, hC75⟩, hB29⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hjoint
      have hp2 : e.1 = 2 := hjoint.2
      have hprof : psiP e.1 n 29 j 20 18 30 ≤
          phiP 29 18 30 6 (fun x => joint29_B.getD x 0) (some 75) (Nat.log e.1 n) := by
        rw [hp2]
        exact L3_3_profile_bound (by decide) (by omega) hij hjn (by omega) (by omega) (by omega) (by decide)
          joint29_valid.1 (fun x h1 h2 => ⟨75, rfl, joint29_valid.2 x h1 h2⟩)
      have hall_k : ∀ k, phiP 29 18 30 6 (fun x => joint29_B.getD x 0) (some 75) k ≤
          (30 : ℤ) * ((max k 6 : ℕ) : ℤ) - ((30 : ℤ) * 6 - 105) :=
        L3_3_phiP_all_k (by omega) le_rfl
          (fun c hc => by cases hc; simp)
          (fun x hx => by
            have h := of_decide_eq_true (checkBinAux_sound _ 6 0 29 (by decide) hB29 x (by omega) hx)
            simpa using h)
      constructor
      · intro n2 hn2 hn2_81
        have hfl2 : floorLogP n2 e.1 = Nat.log e.1 n2 := floorLogP_eq_natLog he.1.one_lt (by omega) hn2_81
        have hmono : Nat.log e.1 n ≤ Nat.log e.1 n2 := Nat.log_mono_right hn2
        have hle : psiP e.1 n 29 j 20 18 30 ≤
            (30 : ℤ) * ((max (floorLogP n2 e.1) 6 : ℕ) : ℤ) - ((30 : ℤ) * 6 - 105) := by
          rw [hfl2]
          exact le_trans (le_trans hprof (hall_k (Nat.log e.1 n)))
            (by have : max (Nat.log e.1 n) 6 ≤ max (Nat.log e.1 n2) 6 := max_le_max_right 6 hmono
                have : ((max (Nat.log e.1 n) 6 : ℕ) : ℤ) ≤ ((max (Nat.log e.1 n2) 6 : ℕ) : ℤ) := by exact_mod_cast this
                linarith)
        exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogp_nn) (hmul_hi _)
      · intro hna_n
        have hk6 : 6 ≤ Nat.log e.1 n := le_trans (by rwa [← hp2, hfl_na] at hk6_na) (Nat.log_mono_right hna_n)
        have hmax_eq : max (Nat.log e.1 n) 6 = Nat.log e.1 n := Nat.max_eq_left hk6
        have h75 : (30 : ℤ) * 6 - 105 = 75 := rfl
        have hlin : psiP e.1 n 29 j 20 18 30 ≤ (30 : ℤ) * (Nat.log e.1 n : ℤ) - 75 := by
          have h := le_trans hprof (hall_k (Nat.log e.1 n)); rw [hmax_eq, h75] at h; exact h
        have hpsi_r : (psiP e.1 n 29 j 20 18 30 : ℝ) ≤ (30 : ℝ) * (Nat.log e.1 n : ℝ) - (75 : ℝ) := by
          exact_mod_cast hlin
        have h1 := mul_le_mul_of_nonneg_right hpsi_r hlogp_nn
        have h2 := mul_le_mul_of_nonneg_left hlog_pow (by norm_num : (0 : ℝ) ≤ 30)
        have h3 : (((75 : ℤ) * (if 0 ≤ (75 : ℤ) then e.2.1 else e.2.2) : ℤ) : ℝ) / (SCALE : ℝ) ≤ (75 : ℝ) * Real.log (e.1 : ℝ) := by
          simpa using hmul_lo 75
        rw [h75, Nat.cast_ofNat]
        linarith
    · simp only [hjoint, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      cases hlu : lookupLvl e.1 lvlMeta with
      | none =>
        -- Case 3: Trivial Kummer
        have htriv : psiP e.1 n i j La Lb E ≤ (E : ℤ) * (Nat.log e.1 n : ℤ) :=
          psiP_le_E_mul_log he.1 (by omega)
        constructor
        · intro n2 hn2 hn2_81
          have hfl2 : floorLogP n2 e.1 = Nat.log e.1 n2 := floorLogP_eq_natLog he.1.one_lt (by omega) hn2_81
          have hle : psiP e.1 n i j La Lb E ≤ (E : ℤ) * (floorLogP n2 e.1 : ℤ) := by
            rw [hfl2]; exact le_trans htriv (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log_mono_right hn2) (Int.natCast_nonneg E))
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogp_nn) (hmul_hi _)
        · intro _
          have hpsi_r : (psiP e.1 n i j La Lb E : ℝ) ≤ (E : ℝ) * (Nat.log e.1 n : ℝ) := by exact_mod_cast htriv
          have h1 := mul_le_mul_of_nonneg_right hpsi_r hlogp_nn
          have h2 := mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg E)
          simp only [zero_mul, Int.cast_zero, zero_div, sub_zero]
          nlinarith
      | some val =>
        -- Case 4: `levelSumUb` profile with O(1) `L3_3_phiP_all_k`
        rcases val with ⟨M, B_star, K_lin, C_const⟩
        rw [hlu] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hM1, hQ_ge, hMK, hK_na, hQprev128⟩, hokC⟩, hokB⟩
        have hC_ge : ∀ x, i ≤ x → x < e.1 ^ M → ∃ c : ℤ, C_const = some c ∧
            ∀ y < e.1 ^ M, (∑ r ∈ Finset.Icc 1 M, deltaQ i La Lb E (e.1 ^ r) x y) ≤ c := by
          intro x hix hxQ
          have hiQ : i < e.1 ^ M := by omega
          simp only [hiQ, ↓reduceIte] at hokC
          cases hC : C_const with
          | none => rw [hC] at hokC; cases hokC
          | some c =>
            rw [hC] at hokC
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hokC
            refine ⟨c, rfl, fun y _ => ?_⟩
            have h1 := sum_deltaQ_ge_i_le_levelSumUb_pred (i := i) (La := La) (Lb := Lb) (E := E)
              (p := e.1) (M := M) (x := x) (y := y) he.1.pos hM1 hQ_ge hix hxQ
            have h2 := of_decide_eq_true (checkBinAux_sound _ 7 0 (e.1 ^ (M - 1)) (by norm_num; exact hQprev128) hokC.1
              (x % e.1 ^ (M - 1)) (Nat.zero_le _) (by simpa using Nat.mod_lt x (pow_pos he.1.pos (M - 1))))
            exact le_trans h1 h2
        have hC_lin : ∀ c, C_const = some c → c ≤ B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ) := by
          intro c hC
          by_cases hiQ : i < e.1 ^ M
          · simp only [hiQ, ↓reduceIte, hC, Bool.and_eq_true, decide_eq_true_eq] at hokC; exact hokC.2
          · simp only [hiQ, ↓reduceIte, hC, decide_eq_true_eq] at hokC; exact hokC
        have hB_lin : ∀ x < i, levelSumUb i La Lb E e.1 M x +
            (sPlus i Lb E x : ℤ) * ((K_lin - M : ℕ) : ℤ) ≤ B_star + (E : ℤ) * ((K_lin - M : ℕ) : ℤ) :=
          fun x hx => of_decide_eq_true (checkBinAux_sound _ 7 0 i (by norm_num; exact hi128) hokB x (by omega) (by omega))
        have hprof := L3_3_profile_bound he.1 hi hij hjn hLa hLb hM1 hQ_ge
          (fun x _ y _ => sum_deltaQ_le_levelSumUb he.1.pos) hC_ge
        have hall_k := L3_3_phiP_all_k hi hMK hC_lin hB_lin
        constructor
        · intro n2 hn2 hn2_81
          have hfl2 : floorLogP n2 e.1 = Nat.log e.1 n2 := floorLogP_eq_natLog he.1.one_lt (by omega) hn2_81
          have hmono : Nat.log e.1 n ≤ Nat.log e.1 n2 := Nat.log_mono_right hn2
          have hle : psiP e.1 n i j La Lb E ≤
              (E : ℤ) * ((max (floorLogP n2 e.1) K_lin : ℕ) : ℤ) - ((E : ℤ) * (M : ℤ) - B_star) := by
            rw [hfl2]
            have h1 := le_trans hprof (hall_k (Nat.log e.1 n))
            have h2 : max (Nat.log e.1 n) K_lin ≤ max (Nat.log e.1 n2) K_lin := max_le_max_right K_lin hmono
            have h3 : (E : ℤ) * ((max (Nat.log e.1 n) K_lin : ℕ) : ℤ) ≤
                (E : ℤ) * ((max (Nat.log e.1 n2) K_lin : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Int.natCast_nonneg E)
            linarith
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlogp_nn) (hmul_hi _)
        · intro hna_n
          have hkK : K_lin ≤ Nat.log e.1 n := le_trans (by rwa [hfl_na] at hK_na) (Nat.log_mono_right hna_n)
          have hmax_eq : max (Nat.log e.1 n) K_lin = Nat.log e.1 n := Nat.max_eq_left hkK
          have hlin : psiP e.1 n i j La Lb E ≤ (E : ℤ) * (Nat.log e.1 n : ℤ) - ((E : ℤ) * (M : ℤ) - B_star) := by
            have h := le_trans hprof (hall_k (Nat.log e.1 n)); rwa [hmax_eq] at h
          have hpsi_r : (psiP e.1 n i j La Lb E : ℝ) ≤
              (E : ℝ) * (Nat.log e.1 n : ℝ) - (((E : ℤ) * (M : ℤ) - B_star : ℤ) : ℝ) := by exact_mod_cast hlin
          have h1 := mul_le_mul_of_nonneg_right hpsi_r hlogp_nn
          have h2 := mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg E)
          have h3 := hmul_lo ((E : ℤ) * (M : ℤ) - B_star)
          linarith

private lemma checkSeat3Grid_pair {i B La Lb E Pn : ℕ} {cLogLo : ℤ} {na : ℕ}
    {lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)} {useJoint29 : Bool} :
    ∀ {grid : List ℕ}, checkSeat3Grid i B La Lb E Pn cLogLo na lvlMeta useJoint29 grid = true →
      ∀ {n1 n2 : ℕ}, (n1, n2) ∈ grid.zip grid.tail →
        n1 < n2 ∧ n2 ≤ na ∧ i < n1 ∧
        seat3RhsHi B La Lb E (n2 - 1) lvlMeta useJoint29 < seat3HLo i E Pn cLogLo n1 := by
  intro grid
  induction grid with
  | nil => intro h; simp [checkSeat3Grid] at h
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ hmem; simp at hmem
    | cons b rest' =>
      intro hchk n1 n2 hmem
      unfold checkSeat3Grid at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨h1, h2, h3⟩, h4⟩, hrest⟩
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · exact ⟨h1, h2, h3, h4⟩
      · exact ih hrest hmem'

private theorem seat3_cert_sound {i B La Lb N_cert b : ℕ} {grid : List ℕ}
    {lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)} {useJoint29 : Bool}
    (hchk : checkSeat3Cert i B La Lb N_cert b grid lvlMeta useJoint29 = true) :
    ∀ n j : ℕ, N_cert ≤ n → ¬ IsCounterexampleAt B n i j := by
  unfold checkSeat3Cert at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hi3, hi113, hiB, hBi1, hB114, hLa1, hLai, hLb1, hLbi, hEge, hb80, hN_ge, hN_na, hslope⟩,
    hhead⟩, hlast⟩, hps_ok⟩, hokAsymp⟩, hgrid⟩
  set E := 2 * La + Lb - (i - 1)
  set Sa := La * (La + 1) / 2
  set Sb := Lb * (Lb + 1) / 2
  set Pn_v := 2 * Sa + Sb
  set ps := pltLt114.filter (fun e => decide (e.1 < B))
  set piB := ps.length
  set na := 2 ^ b
  set savLo := ps.foldl (fun acc e => acc + evalPrimeSavLo La Lb E lvlMeta useJoint29 e) 0
  set cLogLo := (2 * (Sa : ℤ)) * LN2_LO + 2 * (getFacSup La).2.2 + (getFacSup Lb).2.2 -
      (E : ℤ) * (getFacSup i).2.1
  have hE_pos : 0 < E := by dsimp only [E]; omega
  have hna1 : 1 ≤ na := Nat.one_le_two_pow
  have hna81 : na < 2 ^ 81 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hi_r : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
  have hsubi : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ i)]; simp
  have hcLog_le : (cLogLo : ℝ) / (SCALE : ℝ) ≤
      (Sa : ℝ) * Real.log 4 + 2 * Real.log (superfactorial La : ℝ) +
      Real.log (superfactorial Lb : ℝ) - (E : ℝ) * Real.log (i.factorial : ℝ) := by
    have hln4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hln2 := ln2_bounds.1
    have hfsLa := (getFacSup_spec (by omega : La ≤ 113)).2.2
    have hfsLb := (getFacSup_spec (by omega : Lb ≤ 113)).2.2
    have hfsi := (getFacSup_spec (by omega : i ≤ 113)).2.1
    have h1 : (2 * (Sa : ℝ)) * ((LN2_LO : ℝ) / (SCALE : ℝ)) ≤ (Sa : ℝ) * Real.log 4 := by
      rw [hln4]; nlinarith [Nat.cast_nonneg (α := ℝ) Sa]
    have h2 : (E : ℝ) * Real.log (i.factorial : ℝ) ≤ (E : ℝ) * (((getFacSup i).2.1 : ℝ) / (SCALE : ℝ)) :=
      mul_le_mul_of_nonneg_left hfsi (Nat.cast_nonneg E)
    dsimp only [cLogLo]
    push_cast
    simp only [sub_div, add_div, mul_div_assoc]
    linarith
  have hps_all_ok : ∀ e ∈ ps, checkOnePrime i La Lb E na lvlMeta useJoint29 e = true :=
    List.all_eq_true.mp hps_ok
  have hps_v : ∀ e ∈ ps, e.1.Prime ∧ (e.2.1 : ℝ) / (SCALE : ℝ) ≤ Real.log (e.1 : ℝ) ∧
      Real.log (e.1 : ℝ) ≤ (e.2.2 : ℝ) / (SCALE : ℝ) :=
    fun e he => let v := pltLt114_valid.2.1 e (List.mem_filter.mp he).1; ⟨v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  intro n j hnN hce
  have hce' := hce
  rcases hce with ⟨hi1, hij, hjn, _⟩
  have hlog_main := L3_1_three_way_coupled_log hce' hi3 hiB hLai hLbi hE_pos
  dsimp only at hlog_main
  change (E : ℝ) * Real.log (Nat.choose n i : ℝ) + (Sa : ℝ) * Real.log 4 +
      2 * Real.log (superfactorial La : ℝ) + Real.log (superfactorial Lb : ℝ) <
      (Pn_v : ℝ) * Real.log (n : ℝ) +
        ∑ p ∈ (Finset.range B).filter Nat.Prime, (psiP p n i j La Lb E : ℝ) * Real.log (p : ℝ) at hlog_main
  have hpair := log_choose_ge_linear_err hi1 (by omega : i < n)
  have hmul_pair := mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg E)
  have hsum_eq := sum_primes_lt_eq_rangeValid pltLt114_valid hB114 (fun p => (psiP p n i j La Lb E : ℝ) * Real.log (p : ℝ))
  have hlt_main :
      ((E : ℝ) * (i : ℝ) - (Pn_v : ℝ)) * Real.log (n : ℝ) -
      ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) +
      (cLogLo : ℝ) / (SCALE : ℝ) <
      (ps.map (fun e => (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ))).sum := by
    rw [← hsum_eq]
    have hmul_eq : (E : ℝ) * ((i : ℝ) * Real.log (n : ℝ) -
        (i : ℝ) * ((i : ℝ) - 1) / (2 * ((n : ℝ) - (i : ℝ) + 1)) - Real.log (i.factorial : ℝ)) =
        (E : ℝ) * (i : ℝ) * Real.log (n : ℝ) -
        ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) -
        (E : ℝ) * Real.log (i.factorial : ℝ) := by ring
    linarith
  have hEiPn_nn : (0 : ℝ) ≤ (E : ℝ) * (i : ℝ) - (Pn_v : ℝ) := by
    have : (Pn_v : ℝ) ≤ ((E * i : ℕ) : ℝ) := by exact_mod_cast (by omega : Pn_v ≤ E * i)
    push_cast at this; linarith
  have hnum_nn : (0 : ℝ) ≤ (E : ℝ) * (i : ℝ) * ((i : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg E) (Nat.cast_nonneg i)) (by linarith)
  by_cases hna : na ≤ n
  · -- Asymptotic regime: n ≥ 2^b
    have hrhs_asymp :
        (ps.map (fun e => (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ))).sum ≤
        (piB : ℝ) * ((E : ℝ) * Real.log (n : ℝ)) - (savLo : ℝ) / (SCALE : ℝ) := by
      dsimp only [savLo]
      rw [foldl_add_int_eq_sum (evalPrimeSavLo La Lb E lvlMeta useJoint29), zero_add]
      have hlist : ∀ (xs : List (ℕ × ℤ × ℤ)),
          (∀ e ∈ xs, (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ) ≤
            (E : ℝ) * Real.log (n : ℝ) - (evalPrimeSavLo La Lb E lvlMeta useJoint29 e : ℝ) / (SCALE : ℝ)) →
          (xs.map (fun e => (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ))).sum ≤
            (xs.length : ℝ) * ((E : ℝ) * Real.log (n : ℝ)) -
            (((xs.map (evalPrimeSavLo La Lb E lvlMeta useJoint29)).sum : ℤ) : ℝ) / (SCALE : ℝ) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x rest ih =>
          intro hv
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            Int.cast_add, add_div]
          have h1 := hv x List.mem_cons_self
          have h2 := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
          linarith
      exact hlist ps (fun e he =>
        (checkOnePrime_sound (hps_all_ok e he) (hps_v e he) rfl hLai hLbi hi1 (by omega) hna1 hna81 n j hij hjn).2 hna)
    have herr_le : ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) ≤
        (divCeilZ ((SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (2 * (na - i + 1)) : ℝ) / (SCALE : ℝ) := by
      have hna_gt : (i : ℝ) < (na : ℝ) := by exact_mod_cast (by omega : i < na)
      have hna_n_r : (na : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
      have h1 : ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) ≤
          ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((na : ℝ) - (i : ℝ) + 1)) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith) (by linarith)
      have hc := div_le_div_of_nonneg_right
        (le_divCeilZ (a := (SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (b := 2 * (na - i + 1)) (by omega))
        scale_pos.le
      have hsub2 : ((na - i : ℕ) : ℝ) = (na : ℝ) - (i : ℝ) := Nat.cast_sub (by omega : i ≤ na)
      push_cast at hc; rw [hsubi, hsub2] at hc
      have hden : 2 * ((na : ℝ) - (i : ℝ) + 1) ≠ 0 := by linarith
      have heq : (SCALE : ℝ) * (E : ℝ) * (i : ℝ) * ((i : ℝ) - 1) / (2 * ((na : ℝ) - (i : ℝ) + 1)) / (SCALE : ℝ) =
          (E : ℝ) * (i : ℝ) * ((i : ℝ) - 1) / (2 * ((na : ℝ) - (i : ℝ) + 1)) := by
        field_simp [ne_of_gt scale_pos, hden]
      linarith
    have hslope_pos : (0 : ℝ) < ((E : ℝ) * (i : ℝ) - (Pn_v : ℝ)) - (piB : ℝ) * (E : ℝ) := by
      have : ((Pn_v + E * piB : ℕ) : ℝ) < ((E * i : ℕ) : ℝ) := by exact_mod_cast hslope
      push_cast at this; linarith
    have hlog_ge : (b : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((2 ^ b : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hna)
      rw [Nat.cast_pow, Real.log_pow] at h1; push_cast at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hslope_pos.le
    have hln2 := ln2_bounds
    have hlo_t : ((E : ℝ) * (i : ℝ) - (Pn_v : ℝ)) * ((b : ℝ) * ((LN2_LO : ℝ) / (SCALE : ℝ))) ≤
        ((E : ℝ) * (i : ℝ) - (Pn_v : ℝ)) * ((b : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln2.1 (Nat.cast_nonneg b)) hEiPn_nn
    have hhi_t : ((E : ℝ) * (piB : ℝ)) * ((b : ℝ) * Real.log 2) ≤
        ((E : ℝ) * (piB : ℝ)) * ((b : ℝ) * ((LN2_HI : ℝ) / (SCALE : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln2.2 (Nat.cast_nonneg b)) (by positivity)
    have hokA_r := div_lt_div_of_pos_right (by exact_mod_cast hokAsymp :
      (((E : ℤ) * (piB : ℤ) * (b : ℤ) * LN2_HI - savLo : ℤ) : ℝ) <
      ((((((E * i : ℕ) : ℤ) - (Pn_v : ℤ)) * (b : ℤ) * LN2_LO -
        divCeilZ ((SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (2 * (na - i + 1)) + cLogLo) : ℤ) : ℝ))
      scale_pos
    push_cast at hokA_r
    simp only [sub_div, add_div, mul_div_assoc] at hokA_r
    linarith
  · -- Finite coarse-grid regime: N_cert ≤ n < 2^b
    push Not at hna
    obtain ⟨n1, n2, hmem, hn1, hn2⟩ := grid_interval_exists grid N_cert na hhead hlast hnN hna
    obtain ⟨hn12, hn2_le, hi_lt_n1, hstep⟩ := checkSeat3Grid_pair hgrid hmem
    have hn2_lt81 : n2 - 1 < 2 ^ 81 := by omega
    have hrhs_grid :
        (ps.map (fun e => (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ))).sum ≤
        (seat3RhsHi B La Lb E (n2 - 1) lvlMeta useJoint29 : ℝ) / (SCALE : ℝ) := by
      unfold seat3RhsHi
      rw [foldl_add_int_eq_sum (evalPrimeO1Hi La Lb E (n2 - 1) lvlMeta useJoint29), zero_add]
      have hlist : ∀ (xs : List (ℕ × ℤ × ℤ)),
          (∀ e ∈ xs, (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ) ≤
            (evalPrimeO1Hi La Lb E (n2 - 1) lvlMeta useJoint29 e : ℝ) / (SCALE : ℝ)) →
          (xs.map (fun e => (psiP e.1 n i j La Lb E : ℝ) * Real.log (e.1 : ℝ))).sum ≤
            (((xs.map (evalPrimeO1Hi La Lb E (n2 - 1) lvlMeta useJoint29)).sum : ℤ) : ℝ) / (SCALE : ℝ) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x rest ih =>
          intro hv
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          have h1 := hv x List.mem_cons_self
          have h2 := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
          linarith
      exact hlist ps (fun e he =>
        (checkOnePrime_sound (hps_all_ok e he) (hps_v e he) rfl hLai hLbi hi1 (by omega) hna1 hna81 n j hij hjn).1 (n2 - 1) (by omega) hn2_lt81)
    have hln_n1 : ((lnBounds n1).1 : ℝ) / (SCALE : ℝ) ≤ Real.log (n : ℝ) :=
      le_trans (lnBounds_spec (by omega : 1 ≤ n1) (by omega)).1
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n1)) (by exact_mod_cast hn1))
    have herr_le : ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) ≤
        (divCeilZ ((SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (2 * (n1 - i + 1)) : ℝ) / (SCALE : ℝ) := by
      have hn1_gt : (i : ℝ) < (n1 : ℝ) := by exact_mod_cast hi_lt_n1
      have hn1_n_r : (n1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1 : ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n : ℝ) - (i : ℝ) + 1)) ≤
          ((E : ℝ) * (i : ℝ) * ((i : ℝ) - 1)) / (2 * ((n1 : ℝ) - (i : ℝ) + 1)) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith) (by linarith)
      have hc := div_le_div_of_nonneg_right
        (le_divCeilZ (a := (SCALE : ℤ) * (E : ℤ) * (i : ℤ) * ((i - 1 : ℕ) : ℤ)) (b := 2 * (n1 - i + 1)) (by omega))
        scale_pos.le
      have hsub2 : ((n1 - i : ℕ) : ℝ) = (n1 : ℝ) - (i : ℝ) := Nat.cast_sub (by omega : i ≤ n1)
      push_cast at hc; rw [hsubi, hsub2] at hc
      have hden : 2 * ((n1 : ℝ) - (i : ℝ) + 1) ≠ 0 := by linarith
      have heq : (SCALE : ℝ) * (E : ℝ) * (i : ℝ) * ((i : ℝ) - 1) / (2 * ((n1 : ℝ) - (i : ℝ) + 1)) / (SCALE : ℝ) =
          (E : ℝ) * (i : ℝ) * ((i : ℝ) - 1) / (2 * ((n1 : ℝ) - (i : ℝ) + 1)) := by
        field_simp [ne_of_gt scale_pos, hden]
      linarith
    have hstep_r := div_lt_div_of_pos_right
      (by exact_mod_cast hstep : (seat3RhsHi B La Lb E (n2 - 1) lvlMeta useJoint29 : ℝ) < (seat3HLo i E Pn_v cLogLo n1 : ℝ))
      scale_pos
    dsimp only [seat3HLo] at hstep_r
    push_cast at hstep_r
    simp only [sub_div, add_div, mul_div_assoc] at hstep_r
    have hmul := mul_le_mul_of_nonneg_left hln_n1 hEiPn_nn
    linarith

private lemma s3_29_ok : checkSeat3Cert 29 29 20 18 756 40 [756, 1024, 1331, 2197, 3125, 4913, 6859, 12167, 15625, 16807, 19683, 28561, 59049, 117649, 161051, 279841, 390625, 823543, 1771561, 2476099, 4826809, 6436343, 14348907, 33554432, 62748517, 148035889, 282475249, 815730721, 1977326743, 4294967296, 10604499373, 25937424601, 78310985281, 152587890625, 322687697779, 1099511627776] [(3, 4, (50 : ℤ), 4, (some (20 : ℤ))), (5, 3, (45 : ℤ), 3, (some (15 : ℤ))), (7, 2, (29 : ℤ), 2, (some (-1 : ℤ))), (11, 2, (39 : ℤ), 2, (some (9 : ℤ))), (13, 2, (35 : ℤ), 2, (some (5 : ℤ))), (17, 2, (40 : ℤ), 2, (some (10 : ℤ))), (19, 2, (34 : ℤ), 2, (some (4 : ℤ)))] true = true := by decide
private lemma s3_35_ok : checkSeat3Cert 35 35 24 23 5000 46 [5000, 12167, 19683, 28561, 29791, 32768, 59049, 117649, 177147, 371293, 707281, 1419857, 2476099, 4826809, 9765625, 20511149, 40353607, 62748517, 148035889, 410338673, 887503681, 1977326743, 6103515625, 16983563041, 30517578125, 94143178827, 285311670611, 847288609443, 2015993900449, 6131066257801, 23298085122481, 41426511213649, 70368744177664] [(3, 4, (78 : ℤ), 4, (some (41 : ℤ))), (5, 3, (23 : ℤ), 3, (some (-14 : ℤ))), (7, 2, (22 : ℤ), 2, (some (-15 : ℤ))), (11, 2, (38 : ℤ), 2, (some (1 : ℤ))), (13, 2, (48 : ℤ), 2, (some (11 : ℤ))), (17, 2, (37 : ℤ), 2, (some (0 : ℤ))), (19, 2, (54 : ℤ), 2, (some (17 : ℤ))), (23, 2, (42 : ℤ), 2, (some (5 : ℤ)))] false = true := by decide
private lemma s3_36_ok : checkSeat3Cert 36 36 24 24 5000 30 [5000, 8192, 14641, 24389, 29791, 32768, 59049, 117649, 262144, 531441, 923521, 1771561, 4782969, 14348907, 33554432, 62748517, 214358881, 815730721, 1073741824] [(3, 4, (14 : ℤ), 4, (some (-23 : ℤ))), (5, 3, (39 : ℤ), 3, (some (2 : ℤ))), (7, 2, (38 : ℤ), 2, (some (1 : ℤ))), (11, 2, (40 : ℤ), 2, (some (3 : ℤ))), (13, 2, (49 : ℤ), 2, (some (12 : ℤ))), (17, 2, (38 : ℤ), 2, (some (1 : ℤ))), (23, 2, (43 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_37_ok : checkSeat3Cert 37 37 25 24 5000 25 [5000, 6859, 12167, 19683, 28561, 29791, 32768, 59049, 117649, 279841, 707281, 1594323, 4782969, 19487171, 33554432] [(3, 4, (49 : ℤ), 4, (some (11 : ℤ))), (5, 3, (48 : ℤ), 3, (some (10 : ℤ))), (7, 2, (43 : ℤ), 2, (some (5 : ℤ))), (11, 2, (44 : ℤ), 2, (some (6 : ℤ))), (13, 2, (51 : ℤ), 2, (some (13 : ℤ))), (17, 2, (42 : ℤ), 2, (some (4 : ℤ))), (23, 2, (46 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_38_ok : checkSeat3Cert 38 38 25 25 5000 53 [5000, 8192, 15625, 24389, 29791, 50653, 83521, 130321, 262144, 524288, 923521, 1771561, 2476099, 4826809, 9765625, 20511149, 40353607, 62748517, 129140163, 282475249, 815730721, 1977326743, 3404825447, 8589934592, 17249876309, 30517578125, 94931877133, 282429536481, 762939453125, 2015993900449, 4398046511104, 14507145975869, 34522712143931, 116490258898219, 420707233300201, 952809757913927, 3937376385699289, 9007199254740992] [(3, 4, (59 : ℤ), 4, (some (21 : ℤ))), (5, 3, (54 : ℤ), 3, (some (16 : ℤ))), (7, 2, (46 : ℤ), 2, (some (8 : ℤ))), (11, 2, (46 : ℤ), 2, (some (8 : ℤ))), (13, 2, (52 : ℤ), 2, (some (14 : ℤ))), (17, 2, (43 : ℤ), 2, (some (5 : ℤ))), (19, 2, (21 : ℤ), 2, (some (-17 : ℤ))), (23, 2, (47 : ℤ), 2, (some (9 : ℤ)))] false = true := by decide
private lemma s3_39_ok : checkSeat3Cert 39 39 26 26 5000 35 [5000, 6859, 12167, 19683, 28561, 32768, 50653, 83521, 130321, 262144, 531441, 923521, 1771561, 2476099, 4826809, 9765625, 24137569, 47045881, 69343957, 148035889, 410338673, 893871739, 2357947691, 6975757441, 17249876309, 34359738368] [(3, 4, (32 : ℤ), 4, (some (-8 : ℤ))), (11, 2, (52 : ℤ), 2, (some (12 : ℤ))), (13, 2, (18 : ℤ), 2, (some (-22 : ℤ))), (17, 2, (47 : ℤ), 2, (some (7 : ℤ))), (19, 2, (38 : ℤ), 2, (some (-2 : ℤ))), (23, 2, (52 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_40_ok : checkSeat3Cert 40 40 28 26 5000 31 [5000, 6859, 12167, 16807, 24389, 29791, 32768, 50653, 78125, 130321, 177147, 279841, 531441, 923521, 1771561, 2476099, 4826809, 14348907, 33554432, 67108864, 214358881, 815730721, 2147483648] [(5, 3, (38 : ℤ), 3, (some (-5 : ℤ))), (13, 2, (40 : ℤ), 2, (some (-3 : ℤ))), (17, 2, (51 : ℤ), 2, (some (8 : ℤ))), (19, 2, (46 : ℤ), 2, (some (3 : ℤ))), (23, 2, (59 : ℤ), 2, (some (16 : ℤ)))] false = true := by decide
private lemma s3_41_ok : checkSeat3Cert 41 42 28 27 5000 67 [5000, 6859, 12167, 19683, 28561, 50653, 68921, 83521, 117649, 161051, 279841, 524288, 923521, 1771561, 2476099, 2825761, 4782969, 6436343, 14348907, 28629151, 47045881, 69343957, 115856201, 214358881, 410338673, 887503681, 1977326743, 3404825447, 6975757441, 16983563041, 27512614111, 78310985281, 137858491849, 285311670611, 678223072849, 1801152661463, 3814697265625, 7984925229121, 23298085122481, 41426511213649, 116490258898219, 327381934393961, 819628286980801, 2213314919066161, 5559060566555523, 13422659310152401, 42052983462257059, 168377826559400929, 550329031716248441, 1350851717672992089, 5559917313492231481, 15181127029874798299, 37252902984619140625, 147573952589676412928] [(3, 4, (83 : ℤ), 4, (some (40 : ℤ))), (5, 3, (59 : ℤ), 3, (some (16 : ℤ))), (7, 2, (62 : ℤ), 2, (some (19 : ℤ))), (11, 2, (62 : ℤ), 2, (some (19 : ℤ))), (13, 2, (42 : ℤ), 2, (some (-1 : ℤ))), (17, 2, (52 : ℤ), 2, (some (9 : ℤ))), (19, 2, (47 : ℤ), 2, (some (4 : ℤ))), (23, 2, (60 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_42_ok : checkSeat3Cert 42 42 28 27 5000 43 [5000, 6859, 12167, 16807, 24389, 29791, 50653, 68921, 83521, 117649, 131072, 161051, 262144, 390625, 707281, 1419857, 1953125, 2825761, 4782969, 6436343, 14348907, 28629151, 48828125, 69343957, 129140163, 268435456, 594823321, 1162261467, 2565726409, 6103515625, 16983563041, 34359738368, 96889010407, 282429536481, 852891037441, 3138428376721, 8796093022208] [(5, 3, (63 : ℤ), 3, (some (21 : ℤ))), (7, 2, (22 : ℤ), 2, (some (-20 : ℤ))), (13, 2, (42 : ℤ), 2, (some (0 : ℤ))), (17, 2, (52 : ℤ), 2, (some (10 : ℤ))), (19, 2, (47 : ℤ), 2, (some (5 : ℤ))), (23, 2, (59 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_43_ok : checkSeat3Cert 43 43 28 28 5000 34 [5000, 6561, 8192, 12167, 16807, 24389, 29791, 32768, 50653, 68921, 83521, 117649, 161051, 279841, 524288, 923521, 1771561, 2825761, 4826809, 9765625, 24137569, 48828125, 115856201, 282475249, 887503681, 2565726409, 8589934592, 17179869184] [(5, 3, (69 : ℤ), 3, (some (27 : ℤ))), (7, 2, (40 : ℤ), 2, (some (-2 : ℤ))), (13, 2, (44 : ℤ), 2, (some (2 : ℤ))), (17, 2, (53 : ℤ), 2, (some (11 : ℤ))), (19, 2, (48 : ℤ), 2, (some (6 : ℤ))), (23, 2, (60 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_44_ok : checkSeat3Cert 44 44 28 28 5000 75 [5000, 6859, 12167, 24389, 50653, 79507, 83521, 117649, 131072, 161051, 279841, 531441, 923521, 1874161, 2825761, 4194304, 5764801, 9765625, 20511149, 43046721, 69343957, 134217728, 214358881, 410338673, 887503681, 2147483648, 4750104241, 8589934592, 16983563041, 27512614111, 78310985281, 152587890625, 285311670611, 549755813888, 1792160394037, 3814697265625, 7984925229121, 22876792454961, 41426511213649, 116490258898219, 327381934393961, 582622237229761, 1125899906842624, 3937376385699289, 12200509765705829, 25408476896404831, 51185893014090757, 177917621779460413, 550329031716248441, 929293739471222707, 2862423051509815793, 10260628712958602189, 27368747340080916343, 73786976294838206464, 266635235464391245607, 925103102315013629321, 4656612873077392578125, 14063084452067724991009, 37778931862957161709568] [(2, 6, (51 : ℤ), 6, (some (10 : ℤ))), (5, 3, (73 : ℤ), 3, (some (32 : ℤ))), (7, 2, (42 : ℤ), 2, (some (1 : ℤ))), (11, 2, (23 : ℤ), 2, (some (-18 : ℤ))), (13, 2, (44 : ℤ), 2, (some (3 : ℤ))), (17, 2, (53 : ℤ), 2, (some (12 : ℤ))), (19, 2, (48 : ℤ), 2, (some (7 : ℤ))), (23, 2, (59 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_45_ok : checkSeat3Cert 45 45 30 29 5000 42 [5000, 6859, 12167, 24389, 50653, 79507, 117649, 161051, 279841, 531441, 1048576, 1874161, 2825761, 4782969, 8388608, 20511149, 47045881, 115856201, 244140625, 594823321, 1977326743, 6103515625, 16983563041, 78310985281, 271818611107, 852891037441, 3512479453921, 4398046511104] [(3, 4, (25 : ℤ), 4, (some (-20 : ℤ))), (5, 3, (44 : ℤ), 3, (some (-1 : ℤ))), (11, 2, (40 : ℤ), 2, (some (-5 : ℤ))), (13, 2, (54 : ℤ), 2, (some (9 : ℤ))), (17, 2, (58 : ℤ), 2, (some (13 : ℤ))), (19, 2, (54 : ℤ), 2, (some (9 : ℤ))), (29, 2, (50 : ℤ), 2, (some (5 : ℤ)))] false = true := by decide
private lemma s3_46_ok : checkSeat3Cert 46 46 31 30 5000 34 [5000, 6561, 12167, 16807, 28561, 50653, 78125, 83521, 117649, 131072, 161051, 279841, 531441, 1048576, 1953125, 3418801, 5764801, 16777216, 43046721, 115856201, 282475249, 887503681, 2565726409, 6975757441, 17179869184] [(11, 2, (44 : ℤ), 2, (some (-3 : ℤ))), (13, 2, (60 : ℤ), 2, (some (13 : ℤ))), (17, 2, (61 : ℤ), 2, (some (14 : ℤ))), (19, 2, (57 : ℤ), 2, (some (10 : ℤ))), (23, 2, (26 : ℤ), 2, (some (-21 : ℤ))), (29, 2, (55 : ℤ), 2, (some (8 : ℤ))), (31, 2, (49 : ℤ), 2, (some (2 : ℤ)))] false = true := by decide
private lemma s3_47_ok : checkSeat3Cert 47 48 31 31 5000 67 [5000, 6859, 14641, 28561, 65536, 103823, 130321, 161051, 279841, 707281, 1771561, 3418801, 4879681, 6436343, 14348907, 28629151, 62748517, 147008443, 244140625, 536870912, 893871739, 2357947691, 6103515625, 10779215329, 17249876309, 30517578125, 94931877133, 271818611107, 506623120463, 1099511627776, 3138428376721, 7984925229121, 23811286661761, 41426511213649, 129961739795077, 420707233300201, 952809757913927, 2384185791015625, 9904578032905937, 25408476896404831, 52599132235830049, 177917621779460413, 558545864083284007, 1490116119384765625, 6582952005840035281, 24417546297445042591, 112455406951957393129, 147573952589676412928] [(2, 6, (137 : ℤ), 6, (some (90 : ℤ))), (3, 4, (91 : ℤ), 4, (some (44 : ℤ))), (5, 3, (79 : ℤ), 3, (some (32 : ℤ))), (7, 2, (66 : ℤ), 2, (some (19 : ℤ))), (11, 2, (46 : ℤ), 2, (some (-1 : ℤ))), (13, 2, (62 : ℤ), 2, (some (15 : ℤ))), (17, 2, (62 : ℤ), 2, (some (15 : ℤ))), (19, 2, (58 : ℤ), 2, (some (11 : ℤ))), (23, 2, (43 : ℤ), 2, (some (-4 : ℤ))), (29, 2, (56 : ℤ), 2, (some (9 : ℤ))), (31, 2, (50 : ℤ), 2, (some (3 : ℤ)))] false = true := by decide
private lemma s3_48_ok : checkSeat3Cert 48 48 33 32 5000 40 [5000, 8192, 16384, 29791, 68921, 103823, 131072, 177147, 371293, 923521, 1953125, 4194304, 6436343, 19487171, 48828125, 147008443, 387420489, 893871739, 2565726409, 6975757441, 17249876309, 78310985281, 274877906944, 852891037441, 1099511627776] [(2, 6, (-12 : ℤ), 6, (some (-63 : ℤ))), (3, 4, (66 : ℤ), 4, (some (15 : ℤ))), (11, 2, (54 : ℤ), 2, (some (3 : ℤ))), (13, 2, (72 : ℤ), 2, (some (21 : ℤ))), (17, 2, (67 : ℤ), 2, (some (16 : ℤ))), (19, 2, (63 : ℤ), 2, (some (12 : ℤ))), (23, 2, (52 : ℤ), 2, (some (1 : ℤ))), (29, 2, (65 : ℤ), 2, (some (14 : ℤ))), (31, 2, (59 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_49_ok : checkSeat3Cert 49 49 34 33 5000 36 [5000, 6561, 12167, 19683, 29791, 59049, 83521, 103823, 130321, 161051, 279841, 531441, 1419857, 2825761, 4879681, 8388608, 20511149, 48828125, 147008443, 387420489, 893871739, 3404825447, 10779215329, 27512614111, 68719476736] [(7, 2, (-28 : ℤ), 2, none), (11, 2, (61 : ℤ), 2, (some (8 : ℤ))), (17, 2, (72 : ℤ), 2, (some (19 : ℤ))), (19, 2, (66 : ℤ), 2, (some (13 : ℤ))), (23, 2, (57 : ℤ), 2, (some (4 : ℤ))), (29, 2, (70 : ℤ), 2, (some (17 : ℤ))), (31, 2, (64 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_50_ok : checkSeat3Cert 50 50 34 34 5000 29 [5000, 6859, 12167, 24389, 50653, 79507, 103823, 130321, 177147, 371293, 923521, 2097152, 4826809, 14348907, 47045881, 147008443, 536870912] [(5, 3, (9 : ℤ), 3, (some (-44 : ℤ))), (7, 3, (51 : ℤ), 3, (some (-2 : ℤ))), (19, 2, (67 : ℤ), 2, (some (14 : ℤ))), (23, 2, (58 : ℤ), 2, (some (5 : ℤ))), (29, 2, (71 : ℤ), 2, (some (18 : ℤ))), (31, 2, (65 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_51_ok : checkSeat3Cert 51 51 35 34 5000 27 [5000, 6561, 8192, 14641, 24389, 50653, 79507, 103823, 130321, 161051, 279841, 707281, 1874161, 4782969, 16777216, 48828125, 134217728] [(7, 3, (58 : ℤ), 3, (some (4 : ℤ))), (17, 2, (24 : ℤ), 2, (some (-30 : ℤ))), (19, 2, (69 : ℤ), 2, (some (15 : ℤ))), (23, 2, (61 : ℤ), 2, (some (7 : ℤ))), (31, 2, (68 : ℤ), 2, (some (14 : ℤ)))] false = true := by decide
private lemma s3_52_ok : checkSeat3Cert 52 52 36 36 5000 24 [5000, 6859, 12167, 24389, 50653, 83521, 130321, 279841, 823543, 2476099, 5764801, 16777216] [(7, 3, (69 : ℤ), 3, (some (12 : ℤ))), (13, 2, (30 : ℤ), 2, (some (-27 : ℤ))), (17, 2, (50 : ℤ), 2, (some (-7 : ℤ))), (23, 2, (65 : ℤ), 2, (some (8 : ℤ))), (31, 2, (75 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_53_ok : checkSeat3Cert 53 54 36 35 5000 30 [5000, 6561, 12167, 24389, 50653, 83521, 130321, 161051, 279841, 707281, 1874161, 4826809, 9765625, 28629151, 115856201, 410338673, 1073741824] [(7, 3, (70 : ℤ), 3, (some (15 : ℤ))), (13, 2, (48 : ℤ), 2, (some (-7 : ℤ))), (17, 2, (50 : ℤ), 2, (some (-5 : ℤ))), (19, 2, (72 : ℤ), 2, (some (17 : ℤ))), (23, 2, (64 : ℤ), 2, (some (9 : ℤ))), (29, 2, (78 : ℤ), 2, (some (23 : ℤ))), (31, 2, (72 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_54_ok : checkSeat3Cert 54 54 36 36 5000 26 [5000, 6859, 12167, 24389, 59049, 103823, 148877, 279841, 823543, 2476099, 5764801, 20511149, 67108864] [(3, 4, (-10 : ℤ), 4, (some (-65 : ℤ))), (7, 3, (75 : ℤ), 3, (some (20 : ℤ))), (13, 2, (50 : ℤ), 2, (some (-5 : ℤ))), (17, 2, (52 : ℤ), 2, (some (-3 : ℤ))), (23, 2, (65 : ℤ), 2, (some (10 : ℤ))), (31, 2, (73 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_55_ok : checkSeat3Cert 55 55 39 36 5000 25 [5000, 6561, 12167, 24389, 59049, 103823, 148877, 279841, 707281, 1953125, 4879681, 19487171, 33554432] [(5, 3, (46 : ℤ), 3, (some (-14 : ℤ))), (11, 2, (33 : ℤ), 2, (some (-27 : ℤ))), (13, 2, (59 : ℤ), 2, (some (-1 : ℤ))), (17, 2, (64 : ℤ), 2, (some (4 : ℤ))), (23, 2, (71 : ℤ), 2, (some (11 : ℤ))), (37, 2, (66 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_56_ok : checkSeat3Cert 56 56 40 39 5000 23 [5000, 6859, 12167, 24389, 59049, 103823, 161051, 371293, 1419857, 4826809, 8388608] [(7, 3, (38 : ℤ), 3, (some (-26 : ℤ))), (11, 2, (62 : ℤ), 2, (some (-2 : ℤ))), (13, 2, (68 : ℤ), 2, (some (4 : ℤ))), (17, 2, (73 : ℤ), 2, (some (9 : ℤ))), (23, 2, (76 : ℤ), 2, (some (12 : ℤ))), (37, 2, (75 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_57_ok : checkSeat3Cert 57 57 40 40 5000 22 [5000, 6561, 12167, 24389, 65536, 130321, 279841, 923521, 2825761, 4194304] [(7, 3, (65 : ℤ), 3, (some (1 : ℤ))), (11, 2, (65 : ℤ), 2, (some (1 : ℤ))), (19, 2, (30 : ℤ), 2, (some (-34 : ℤ))), (23, 2, (77 : ℤ), 2, (some (13 : ℤ))), (37, 2, (76 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_58_ok : checkSeat3Cert 58 58 40 40 5000 21 [5000, 6561, 12167, 24389, 65536, 130321, 279841, 923521, 2097152] [(7, 3, (69 : ℤ), 3, (some (6 : ℤ))), (19, 2, (54 : ℤ), 2, (some (-9 : ℤ))), (29, 2, (36 : ℤ), 2, (some (-27 : ℤ))), (37, 2, (75 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_59_ok : checkSeat3Cert 59 60 40 39 5000 23 [5000, 6561, 12167, 24389, 68921, 130321, 205379, 524288, 1874161, 5764801, 8388608] [(7, 3, (72 : ℤ), 3, (some (11 : ℤ))), (17, 2, (74 : ℤ), 2, (some (13 : ℤ))), (19, 2, (54 : ℤ), 2, (some (-7 : ℤ))), (23, 2, (76 : ℤ), 2, (some (15 : ℤ))), (29, 2, (57 : ℤ), 2, (some (-4 : ℤ))), (37, 2, (72 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_60_ok : checkSeat3Cert 60 60 42 41 5000 21 [5000, 6859, 14641, 29791, 79507, 161051, 390625, 1771561, 2097152] [(5, 3, (54 : ℤ), 3, (some (-12 : ℤ))), (7, 3, (84 : ℤ), 3, (some (18 : ℤ))), (19, 2, (65 : ℤ), 2, (some (-1 : ℤ))), (23, 2, (82 : ℤ), 2, (some (16 : ℤ))), (29, 2, (67 : ℤ), 2, (some (1 : ℤ))), (37, 2, (83 : ℤ), 2, (some (17 : ℤ))), (41, 2, (71 : ℤ), 2, (some (5 : ℤ)))] false = true := by decide
private lemma s3_61_ok : checkSeat3Cert 61 62 42 40 5000 25 [5000, 6561, 12167, 24389, 68921, 148877, 279841, 823543, 2825761, 8388608, 28629151, 33554432] [(7, 3, (87 : ℤ), 3, (some (23 : ℤ))), (11, 2, (77 : ℤ), 2, (some (13 : ℤ))), (13, 2, (83 : ℤ), 2, (some (19 : ℤ))), (17, 2, (84 : ℤ), 2, (some (20 : ℤ))), (19, 2, (64 : ℤ), 2, (some (0 : ℤ))), (23, 2, (81 : ℤ), 2, (some (17 : ℤ))), (29, 2, (66 : ℤ), 2, (some (2 : ℤ))), (37, 2, (80 : ℤ), 2, (some (16 : ℤ))), (41, 2, (68 : ℤ), 2, (some (4 : ℤ)))] false = true := by decide
private lemma s3_62_ok : checkSeat3Cert 62 62 42 42 5000 24 [5000, 6561, 12167, 24389, 68921, 148877, 279841, 823543, 2825761, 9765625, 16777216] [(7, 3, (94 : ℤ), 3, (some (29 : ℤ))), (19, 2, (68 : ℤ), 2, (some (3 : ℤ))), (23, 2, (83 : ℤ), 2, (some (18 : ℤ))), (29, 2, (68 : ℤ), 2, (some (3 : ℤ))), (31, 2, (36 : ℤ), 2, (some (-29 : ℤ))), (37, 2, (83 : ℤ), 2, (some (18 : ℤ))), (41, 2, (71 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_63_ok : checkSeat3Cert 63 63 45 44 5000 22 [5000, 6859, 12167, 28561, 79507, 161051, 371293, 1419857, 4194304] [(7, 3, (42 : ℤ), 3, (some (-30 : ℤ))), (19, 2, (83 : ℤ), 2, (some (11 : ℤ))), (23, 2, (91 : ℤ), 2, (some (19 : ℤ))), (29, 2, (79 : ℤ), 2, (some (7 : ℤ))), (31, 2, (72 : ℤ), 2, (some (0 : ℤ))), (37, 2, (98 : ℤ), 2, (some (26 : ℤ))), (41, 2, (86 : ℤ), 2, (some (14 : ℤ))), (43, 2, (80 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_64_ok : checkSeat3Cert 64 64 45 43 5000 21 [5000, 6859, 14641, 29791, 79507, 177147, 524288, 2097152] [(7, 3, (73 : ℤ), 3, (some (3 : ℤ))), (19, 2, (82 : ℤ), 2, (some (12 : ℤ))), (23, 2, (90 : ℤ), 2, (some (20 : ℤ))), (29, 2, (78 : ℤ), 2, (some (8 : ℤ))), (31, 2, (71 : ℤ), 2, (some (1 : ℤ))), (37, 2, (95 : ℤ), 2, (some (25 : ℤ))), (41, 2, (83 : ℤ), 2, (some (13 : ℤ))), (43, 2, (77 : ℤ), 2, (some (7 : ℤ)))] false = true := by decide
private lemma s3_65_ok : checkSeat3Cert 65 65 45 45 5000 20 [5000, 6561, 12167, 28561, 79507, 177147, 524288, 1048576] [(7, 3, (80 : ℤ), 3, (some (9 : ℤ))), (13, 2, (38 : ℤ), 2, (some (-33 : ℤ))), (19, 2, (86 : ℤ), 2, (some (15 : ℤ))), (29, 2, (80 : ℤ), 2, (some (9 : ℤ))), (31, 2, (73 : ℤ), 2, (some (2 : ℤ))), (41, 2, (86 : ℤ), 2, (some (15 : ℤ))), (43, 2, (80 : ℤ), 2, (some (9 : ℤ)))] false = true := by decide
private lemma s3_66_ok : checkSeat3Cert 66 66 46 46 5000 19 [5000, 6859, 14641, 29791, 83521, 205379, 524288] [(7, 3, (89 : ℤ), 3, (some (16 : ℤ))), (11, 2, (37 : ℤ), 2, (some (-36 : ℤ))), (13, 2, (69 : ℤ), 2, (some (-4 : ℤ))), (29, 2, (83 : ℤ), 2, (some (10 : ℤ))), (31, 2, (78 : ℤ), 2, (some (5 : ℤ))), (41, 2, (91 : ℤ), 2, (some (18 : ℤ))), (43, 2, (85 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_67_ok : checkSeat3Cert 67 68 46 46 5000 21 [5000, 6561, 12167, 28561, 79507, 205379, 707281, 2097152] [(7, 3, (94 : ℤ), 3, (some (22 : ℤ))), (11, 2, (66 : ℤ), 2, (some (-6 : ℤ))), (13, 2, (71 : ℤ), 2, (some (-1 : ℤ))), (19, 2, (92 : ℤ), 2, (some (20 : ℤ))), (29, 2, (83 : ℤ), 2, (some (11 : ℤ))), (31, 2, (78 : ℤ), 2, (some (6 : ℤ))), (37, 2, (102 : ℤ), 2, (some (30 : ℤ))), (41, 2, (90 : ℤ), 2, (some (18 : ℤ))), (43, 2, (84 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_68_ok : checkSeat3Cert 68 68 46 45 5000 20 [5000, 6561, 12167, 28561, 79507, 205379, 707281, 1048576] [(11, 2, (68 : ℤ), 2, (some (-2 : ℤ))), (13, 2, (72 : ℤ), 2, (some (2 : ℤ))), (17, 2, (38 : ℤ), 2, (some (-32 : ℤ))), (29, 2, (82 : ℤ), 2, (some (12 : ℤ))), (31, 2, (77 : ℤ), 2, (some (7 : ℤ))), (37, 2, (99 : ℤ), 2, (some (29 : ℤ))), (41, 2, (87 : ℤ), 2, (some (17 : ℤ))), (43, 2, (81 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_69_ok : checkSeat3Cert 69 69 50 46 5000 20 [5000, 6859, 14641, 32768, 103823, 279841, 1048576] [(13, 2, (83 : ℤ), 2, (some (5 : ℤ))), (17, 2, (67 : ℤ), 2, (some (-11 : ℤ))), (23, 2, (36 : ℤ), 2, (some (-42 : ℤ))), (29, 2, (91 : ℤ), 2, (some (13 : ℤ))), (31, 2, (87 : ℤ), 2, (some (9 : ℤ))), (41, 2, (104 : ℤ), 2, (some (26 : ℤ))), (43, 2, (98 : ℤ), 2, (some (20 : ℤ))), (47, 2, (86 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_70_ok : checkSeat3Cert 70 70 50 48 5000 19 [5000, 6561, 12167, 28561, 83521, 226981, 524288] [(7, 3, (48 : ℤ), 3, (some (-31 : ℤ))), (17, 2, (70 : ℤ), 2, (some (-9 : ℤ))), (23, 2, (70 : ℤ), 2, (some (-9 : ℤ))), (29, 2, (93 : ℤ), 2, (some (14 : ℤ))), (31, 2, (89 : ℤ), 2, (some (10 : ℤ))), (43, 2, (101 : ℤ), 2, (some (22 : ℤ))), (47, 2, (89 : ℤ), 2, (some (10 : ℤ)))] false = true := by decide
private lemma s3_71_ok : checkSeat3Cert 71 72 51 48 5000 21 [5000, 6561, 12167, 28561, 83521, 226981, 707281, 2097152] [(7, 3, (89 : ℤ), 3, (some (9 : ℤ))), (13, 2, (91 : ℤ), 2, (some (11 : ℤ))), (17, 2, (75 : ℤ), 2, (some (-5 : ℤ))), (23, 2, (75 : ℤ), 2, (some (-5 : ℤ))), (29, 2, (95 : ℤ), 2, (some (15 : ℤ))), (31, 2, (91 : ℤ), 2, (some (11 : ℤ))), (41, 2, (110 : ℤ), 2, (some (30 : ℤ))), (43, 2, (104 : ℤ), 2, (some (24 : ℤ))), (47, 2, (92 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_72_ok : checkSeat3Cert 72 72 51 47 5000 20 [5000, 6561, 12167, 29791, 103823, 300763, 1048576] [(7, 3, (93 : ℤ), 3, (some (15 : ℤ))), (13, 2, (92 : ℤ), 2, (some (14 : ℤ))), (17, 2, (75 : ℤ), 2, (some (-3 : ℤ))), (23, 2, (74 : ℤ), 2, (some (-4 : ℤ))), (29, 2, (94 : ℤ), 2, (some (16 : ℤ))), (31, 2, (90 : ℤ), 2, (some (12 : ℤ))), (41, 2, (107 : ℤ), 2, (some (29 : ℤ))), (43, 2, (101 : ℤ), 2, (some (23 : ℤ))), (47, 2, (89 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_73_ok : checkSeat3Cert 73 74 52 51 5000 22 [5000, 5329, 6561, 12167, 28561, 83521, 226981, 531441, 1953125, 4194304] [(7, 3, (114 : ℤ), 3, (some (31 : ℤ))), (11, 2, (108 : ℤ), 2, (some (25 : ℤ))), (13, 2, (102 : ℤ), 2, (some (19 : ℤ))), (17, 2, (85 : ℤ), 2, (some (2 : ℤ))), (19, 2, (119 : ℤ), 2, (some (36 : ℤ))), (23, 2, (84 : ℤ), 2, (some (1 : ℤ))), (29, 2, (100 : ℤ), 2, (some (17 : ℤ))), (31, 2, (96 : ℤ), 2, (some (13 : ℤ))), (41, 2, (118 : ℤ), 2, (some (35 : ℤ))), (43, 2, (112 : ℤ), 2, (some (29 : ℤ))), (47, 2, (100 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_74_ok : checkSeat3Cert 74 74 52 48 5000 21 [5000, 6561, 12167, 29791, 103823, 300763, 1048576, 2097152] [(7, 3, (110 : ℤ), 3, (some (31 : ℤ))), (17, 2, (82 : ℤ), 2, (some (3 : ℤ))), (23, 2, (80 : ℤ), 2, (some (1 : ℤ))), (29, 2, (97 : ℤ), 2, (some (18 : ℤ))), (31, 2, (93 : ℤ), 2, (some (14 : ℤ))), (37, 2, (44 : ℤ), 2, (some (-35 : ℤ))), (41, 2, (111 : ℤ), 2, (some (32 : ℤ))), (43, 2, (105 : ℤ), 2, (some (26 : ℤ))), (47, 2, (93 : ℤ), 2, (some (14 : ℤ)))] false = true := by decide
private lemma s3_75_ok : checkSeat3Cert 75 75 52 49 5000 20 [5000, 5329, 6561, 12167, 28561, 83521, 262144, 923521, 1048576] [(5, 3, (3 : ℤ), 3, (some (-76 : ℤ))), (17, 2, (84 : ℤ), 2, (some (5 : ℤ))), (23, 2, (82 : ℤ), 2, (some (3 : ℤ))), (29, 2, (98 : ℤ), 2, (some (19 : ℤ))), (31, 2, (94 : ℤ), 2, (some (15 : ℤ))), (37, 2, (75 : ℤ), 2, (some (-4 : ℤ))), (43, 2, (106 : ℤ), 2, (some (27 : ℤ))), (47, 2, (94 : ℤ), 2, (some (15 : ℤ)))] false = true := by decide
private lemma s3_76_ok : checkSeat3Cert 76 76 53 50 5000 20 [5000, 5329, 6561, 12167, 28561, 83521, 279841, 1048576] [(17, 2, (90 : ℤ), 2, (some (9 : ℤ))), (19, 2, (42 : ℤ), 2, (some (-39 : ℤ))), (23, 2, (88 : ℤ), 2, (some (7 : ℤ))), (29, 2, (101 : ℤ), 2, (some (20 : ℤ))), (31, 2, (97 : ℤ), 2, (some (16 : ℤ))), (37, 2, (80 : ℤ), 2, (some (-1 : ℤ))), (43, 2, (111 : ℤ), 2, (some (30 : ℤ))), (47, 2, (99 : ℤ), 2, (some (18 : ℤ))), (53, 2, (83 : ℤ), 2, (some (2 : ℤ)))] false = true := by decide
private lemma s3_77_ok : checkSeat3Cert 77 77 52 52 5000 18 [5000, 6561, 12167, 29791, 103823, 262144] [(7, 3, (57 : ℤ), 3, (some (-23 : ℤ))), (11, 2, (41 : ℤ), 2, (some (-39 : ℤ))), (19, 2, (67 : ℤ), 2, (some (-13 : ℤ))), (23, 2, (88 : ℤ), 2, (some (8 : ℤ))), (29, 2, (101 : ℤ), 2, (some (21 : ℤ))), (31, 2, (97 : ℤ), 2, (some (17 : ℤ))), (37, 2, (78 : ℤ), 2, (some (-2 : ℤ))), (47, 2, (98 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_78_ok : checkSeat3Cert 78 78 56 52 5000 19 [5000, 5329, 6561, 12167, 28561, 103823, 357911, 524288] [(11, 2, (81 : ℤ), 2, (some (-6 : ℤ))), (13, 2, (43 : ℤ), 2, (some (-44 : ℤ))), (19, 2, (76 : ℤ), 2, (some (-11 : ℤ))), (23, 2, (104 : ℤ), 2, (some (17 : ℤ))), (31, 2, (105 : ℤ), 2, (some (18 : ℤ))), (37, 2, (93 : ℤ), 2, (some (6 : ℤ))), (47, 2, (113 : ℤ), 2, (some (26 : ℤ))), (53, 2, (95 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_79_ok : checkSeat3Cert 79 80 56 53 5000 21 [5000, 6241, 6859, 8192, 14641, 29791, 83521, 279841, 923521, 2097152] [(11, 2, (85 : ℤ), 2, (some (-2 : ℤ))), (13, 2, (81 : ℤ), 2, (some (-6 : ℤ))), (19, 2, (78 : ℤ), 2, (some (-9 : ℤ))), (23, 2, (106 : ℤ), 2, (some (19 : ℤ))), (29, 2, (110 : ℤ), 2, (some (23 : ℤ))), (31, 2, (106 : ℤ), 2, (some (19 : ℤ))), (37, 2, (94 : ℤ), 2, (some (7 : ℤ))), (47, 2, (114 : ℤ), 2, (some (27 : ℤ))), (53, 2, (96 : ℤ), 2, (some (9 : ℤ)))] false = true := by decide
private lemma s3_80_ok : checkSeat3Cert 80 80 57 56 5000 20 [5000, 6241, 6859, 12167, 28561, 103823, 357911, 1048576] [(5, 3, (61 : ℤ), 3, (some (-30 : ℤ))), (13, 2, (91 : ℤ), 2, (some (0 : ℤ))), (19, 2, (86 : ℤ), 2, (some (-5 : ℤ))), (23, 2, (116 : ℤ), 2, (some (25 : ℤ))), (29, 2, (115 : ℤ), 2, (some (24 : ℤ))), (31, 2, (111 : ℤ), 2, (some (20 : ℤ))), (37, 2, (99 : ℤ), 2, (some (8 : ℤ))), (47, 2, (123 : ℤ), 2, (some (32 : ℤ))), (53, 2, (105 : ℤ), 2, (some (14 : ℤ)))] false = true := by decide
private lemma s3_81_ok : checkSeat3Cert 81 81 58 53 5000 20 [5000, 6241, 6859, 8192, 14641, 29791, 103823, 357911, 1048576] [(3, 4, (-119 : ℤ), 5, none), (13, 2, (94 : ℤ), 2, (some (5 : ℤ))), (19, 2, (88 : ℤ), 2, (some (-1 : ℤ))), (31, 2, (110 : ℤ), 2, (some (21 : ℤ))), (37, 2, (98 : ℤ), 2, (some (9 : ℤ))), (47, 2, (120 : ℤ), 2, (some (31 : ℤ))), (53, 2, (102 : ℤ), 2, (some (13 : ℤ)))] false = true := by decide
private lemma s3_82_ok : checkSeat3Cert 82 82 58 52 5000 19 [5000, 6241, 6859, 8192, 14641, 29791, 103823, 357911, 524288] [(13, 2, (94 : ℤ), 2, (some (7 : ℤ))), (19, 2, (88 : ℤ), 2, (some (1 : ℤ))), (31, 2, (109 : ℤ), 2, (some (22 : ℤ))), (37, 2, (97 : ℤ), 2, (some (10 : ℤ))), (41, 2, (48 : ℤ), 2, (some (-39 : ℤ))), (47, 2, (117 : ℤ), 2, (some (30 : ℤ))), (53, 2, (99 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_83_ok : checkSeat3Cert 83 84 58 57 5000 20 [5000, 6561, 6889, 12167, 28561, 103823, 357911, 1048576] [(11, 2, (112 : ℤ), 2, (some (21 : ℤ))), (13, 2, (105 : ℤ), 2, (some (14 : ℤ))), (19, 2, (95 : ℤ), 2, (some (4 : ℤ))), (23, 2, (122 : ℤ), 2, (some (31 : ℤ))), (29, 2, (120 : ℤ), 2, (some (29 : ℤ))), (31, 2, (114 : ℤ), 2, (some (23 : ℤ))), (37, 2, (102 : ℤ), 2, (some (11 : ℤ))), (41, 2, (87 : ℤ), 2, (some (-4 : ℤ))), (47, 2, (126 : ℤ), 2, (some (35 : ℤ))), (53, 2, (108 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_84_ok : checkSeat3Cert 84 84 58 57 5000 19 [5000, 6561, 8192, 15625, 50653, 205379, 524288] [(7, 3, (79 : ℤ), 3, (some (-11 : ℤ))), (13, 2, (108 : ℤ), 2, (some (18 : ℤ))), (19, 2, (96 : ℤ), 2, (some (6 : ℤ))), (29, 2, (120 : ℤ), 2, (some (30 : ℤ))), (31, 2, (114 : ℤ), 2, (some (24 : ℤ))), (37, 2, (102 : ℤ), 2, (some (12 : ℤ))), (41, 2, (87 : ℤ), 2, (some (-3 : ℤ))), (47, 2, (125 : ℤ), 2, (some (35 : ℤ))), (53, 2, (107 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_85_ok : checkSeat3Cert 85 85 58 57 5000 19 [5000, 6561, 8192, 15625, 50653, 205379, 524288] [(5, 3, (69 : ℤ), 3, (some (-20 : ℤ))), (17, 2, (44 : ℤ), 2, (some (-45 : ℤ))), (19, 2, (97 : ℤ), 2, (some (8 : ℤ))), (31, 2, (114 : ℤ), 2, (some (25 : ℤ))), (37, 2, (102 : ℤ), 2, (some (13 : ℤ))), (41, 2, (87 : ℤ), 2, (some (-2 : ℤ))), (47, 2, (124 : ℤ), 2, (some (35 : ℤ))), (53, 2, (106 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_86_ok : checkSeat3Cert 86 86 58 58 5000 19 [5000, 6241, 6889, 8192, 14641, 50653, 205379, 524288] [(17, 2, (78 : ℤ), 2, (some (-11 : ℤ))), (19, 2, (100 : ℤ), 2, (some (11 : ℤ))), (31, 2, (115 : ℤ), 2, (some (26 : ℤ))), (37, 2, (103 : ℤ), 2, (some (14 : ℤ))), (41, 2, (88 : ℤ), 2, (some (-1 : ℤ))), (43, 2, (48 : ℤ), 2, (some (-41 : ℤ))), (53, 2, (107 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_87_ok : checkSeat3Cert 87 87 60 60 5000 18 [5000, 6241, 6889, 8192, 14641, 50653, 205379, 262144] [(17, 2, (89 : ℤ), 2, (some (-5 : ℤ))), (29, 2, (40 : ℤ), 2, (some (-54 : ℤ))), (37, 2, (109 : ℤ), 2, (some (15 : ℤ))), (41, 2, (98 : ℤ), 2, (some (4 : ℤ))), (43, 2, (88 : ℤ), 2, (some (-6 : ℤ))), (53, 2, (118 : ℤ), 2, (some (24 : ℤ))), (59, 2, (100 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_88_ok : checkSeat3Cert 88 88 60 60 5000 18 [5000, 6241, 6889, 8192, 14641, 50653, 205379, 262144] [(11, 2, (48 : ℤ), 2, (some (-45 : ℤ))), (29, 2, (74 : ℤ), 2, (some (-19 : ℤ))), (37, 2, (109 : ℤ), 2, (some (16 : ℤ))), (41, 2, (98 : ℤ), 2, (some (5 : ℤ))), (43, 2, (88 : ℤ), 2, (some (-5 : ℤ))), (53, 2, (117 : ℤ), 2, (some (24 : ℤ))), (59, 2, (99 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_89_ok : checkSeat3Cert 89 90 60 60 5000 19 [5000, 6859, 7921, 12167, 28561, 103823, 371293, 524288] [(11, 2, (84 : ℤ), 2, (some (-8 : ℤ))), (17, 2, (93 : ℤ), 2, (some (1 : ℤ))), (29, 2, (75 : ℤ), 2, (some (-17 : ℤ))), (37, 2, (109 : ℤ), 2, (some (17 : ℤ))), (41, 2, (98 : ℤ), 2, (some (6 : ℤ))), (43, 2, (88 : ℤ), 2, (some (-4 : ℤ))), (53, 2, (116 : ℤ), 2, (some (24 : ℤ))), (59, 2, (98 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_90_ok : checkSeat3Cert 90 90 64 59 5000 19 [5000, 6561, 7921, 12167, 24389, 79507, 300763, 524288] [(17, 2, (102 : ℤ), 2, (some (4 : ℤ))), (29, 2, (90 : ℤ), 2, (some (-8 : ℤ))), (37, 2, (116 : ℤ), 2, (some (18 : ℤ))), (41, 2, (108 : ℤ), 2, (some (10 : ℤ))), (43, 2, (103 : ℤ), 2, (some (5 : ℤ))), (53, 2, (129 : ℤ), 2, (some (31 : ℤ))), (59, 2, (111 : ℤ), 2, (some (13 : ℤ))), (61, 2, (106 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_91_ok : checkSeat3Cert 91 91 64 62 5000 19 [5000, 6241, 6889, 7921, 8192, 12167, 24389, 79507, 300763, 524288] [(13, 2, (47 : ℤ), 2, (some (-53 : ℤ))), (29, 2, (95 : ℤ), 2, (some (-5 : ℤ))), (37, 2, (119 : ℤ), 2, (some (19 : ℤ))), (41, 2, (111 : ℤ), 2, (some (11 : ℤ))), (43, 2, (106 : ℤ), 2, (some (6 : ℤ))), (59, 2, (116 : ℤ), 2, (some (16 : ℤ))), (61, 2, (110 : ℤ), 2, (some (10 : ℤ)))] false = true := by decide
private lemma s3_92_ok : checkSeat3Cert 92 92 65 61 5000 18 [5000, 6561, 7921, 12167, 28561, 103823, 262144] [(23, 2, (50 : ℤ), 2, (some (-50 : ℤ))), (29, 2, (98 : ℤ), 2, (some (-2 : ℤ))), (37, 2, (120 : ℤ), 2, (some (20 : ℤ))), (41, 2, (112 : ℤ), 2, (some (12 : ℤ))), (43, 2, (108 : ℤ), 2, (some (8 : ℤ))), (59, 2, (117 : ℤ), 2, (some (17 : ℤ))), (61, 2, (111 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_93_ok : checkSeat3Cert 93 93 66 63 5000 18 [5000, 6241, 6889, 7921, 12167, 24389, 79507, 262144] [(23, 2, (86 : ℤ), 2, (some (-17 : ℤ))), (29, 2, (106 : ℤ), 2, (some (3 : ℤ))), (31, 2, (45 : ℤ), 2, (some (-58 : ℤ))), (43, 2, (112 : ℤ), 2, (some (9 : ℤ))), (59, 2, (124 : ℤ), 2, (some (21 : ℤ))), (61, 2, (118 : ℤ), 2, (some (15 : ℤ)))] false = true := by decide
private lemma s3_94_ok : checkSeat3Cert 94 94 66 66 5000 18 [5000, 6561, 7921, 12167, 28561, 103823, 262144] [(23, 2, (90 : ℤ), 2, (some (-15 : ℤ))), (31, 2, (88 : ℤ), 2, (some (-17 : ℤ))), (41, 2, (119 : ℤ), 2, (some (14 : ℤ))), (43, 2, (115 : ℤ), 2, (some (10 : ℤ))), (47, 2, (60 : ℤ), 2, (some (-45 : ℤ))), (61, 2, (123 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_95_ok : checkSeat3Cert 95 95 66 66 5000 18 [5000, 6561, 7921, 12167, 28561, 117649, 262144] [(19, 2, (53 : ℤ), 2, (some (-51 : ℤ))), (23, 2, (91 : ℤ), 2, (some (-13 : ℤ))), (31, 2, (89 : ℤ), 2, (some (-15 : ℤ))), (43, 2, (115 : ℤ), 2, (some (11 : ℤ))), (47, 2, (98 : ℤ), 2, (some (-6 : ℤ))), (61, 2, (122 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_96_ok : checkSeat3Cert 96 96 66 65 5000 17 [5000, 6561, 7921, 12167, 28561, 117649, 131072] [(19, 2, (91 : ℤ), 2, (some (-11 : ℤ))), (23, 2, (91 : ℤ), 2, (some (-11 : ℤ))), (31, 2, (89 : ℤ), 2, (some (-13 : ℤ))), (43, 2, (114 : ℤ), 2, (some (12 : ℤ))), (47, 2, (97 : ℤ), 2, (some (-5 : ℤ))), (61, 2, (119 : ℤ), 2, (some (17 : ℤ)))] false = true := by decide
private lemma s3_97_ok : checkSeat3Cert 97 98 66 66 5000 19 [5000, 6561, 7921, 9409, 12167, 24389, 79507, 357911, 524288] [(19, 2, (94 : ℤ), 2, (some (-8 : ℤ))), (23, 2, (93 : ℤ), 2, (some (-9 : ℤ))), (31, 2, (91 : ℤ), 2, (some (-11 : ℤ))), (43, 2, (115 : ℤ), 2, (some (13 : ℤ))), (47, 2, (98 : ℤ), 2, (some (-4 : ℤ))), (61, 2, (120 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_98_ok : checkSeat3Cert 98 98 66 66 5000 18 [5000, 6561, 7921, 9409, 12167, 24389, 79507, 262144] [(7, 3, (9 : ℤ), 3, (some (-92 : ℤ))), (23, 2, (94 : ℤ), 2, (some (-7 : ℤ))), (31, 2, (92 : ℤ), 2, (some (-9 : ℤ))), (47, 2, (98 : ℤ), 2, (some (-3 : ℤ))), (61, 2, (119 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_99_ok : checkSeat3Cert 99 99 70 66 5000 18 [5000, 6561, 7921, 9409, 12167, 24389, 79507, 262144] [(11, 2, (54 : ℤ), 2, (some (-54 : ℤ))), (23, 2, (107 : ℤ), 2, (some (-1 : ℤ))), (31, 2, (108 : ℤ), 2, (some (0 : ℤ))), (43, 2, (123 : ℤ), 2, (some (15 : ℤ))), (47, 2, (114 : ℤ), 2, (some (6 : ℤ))), (67, 2, (116 : ℤ), 2, (some (8 : ℤ)))] false = true := by decide
private lemma s3_100_ok : checkSeat3Cert 100 100 70 69 5000 18 [5000, 6241, 6889, 7921, 8192, 9409, 12167, 16807, 32768, 117649, 262144] [(5, 3, (12 : ℤ), 3, (some (-98 : ℤ))), (31, 2, (113 : ℤ), 2, (some (3 : ℤ))), (43, 2, (126 : ℤ), 2, (some (16 : ℤ))), (47, 2, (117 : ℤ), 2, (some (7 : ℤ))), (67, 2, (121 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_101_ok : checkSeat3Cert 101 102 70 69 5000 19 [5000, 6561, 7921, 9409, 10201, 12167, 16384, 29791, 83521, 357911, 524288] [(23, 2, (113 : ℤ), 2, (some (4 : ℤ))), (31, 2, (114 : ℤ), 2, (some (5 : ℤ))), (43, 2, (126 : ℤ), 2, (some (17 : ℤ))), (47, 2, (117 : ℤ), 2, (some (8 : ℤ))), (61, 2, (138 : ℤ), 2, (some (29 : ℤ))), (67, 2, (120 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_102_ok : checkSeat3Cert 102 102 70 70 5000 19 [5000, 6241, 6889, 7921, 9409, 10201, 12167, 15625, 28561, 79507, 300763, 524288] [(17, 2, (49 : ℤ), 2, (some (-60 : ℤ))), (31, 2, (116 : ℤ), 2, (some (7 : ℤ))), (43, 2, (127 : ℤ), 2, (some (18 : ℤ))), (47, 2, (118 : ℤ), 2, (some (9 : ℤ))), (67, 2, (121 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_103_ok : checkSeat3Cert 103 104 70 67 5000 20 [5000, 6859, 7921, 9409, 10609, 12167, 14641, 24389, 68921, 262144, 923521, 1048576] [(17, 2, (86 : ℤ), 2, (some (-19 : ℤ))), (31, 2, (110 : ℤ), 2, (some (5 : ℤ))), (43, 2, (124 : ℤ), 2, (some (19 : ℤ))), (47, 2, (115 : ℤ), 2, (some (10 : ℤ))), (61, 2, (132 : ℤ), 2, (some (27 : ℤ))), (67, 2, (114 : ℤ), 2, (some (9 : ℤ)))] false = true := by decide
private lemma s3_104_ok : checkSeat3Cert 104 104 70 70 5000 20 [5000, 6859, 8192, 10201, 10609, 12167, 15625, 28561, 83521, 357911, 1048576] [(13, 2, (52 : ℤ), 2, (some (-55 : ℤ))), (17, 2, (93 : ℤ), 2, (some (-14 : ℤ))), (31, 2, (116 : ℤ), 2, (some (9 : ℤ))), (43, 2, (127 : ℤ), 2, (some (20 : ℤ))), (47, 2, (118 : ℤ), 2, (some (11 : ℤ))), (67, 2, (119 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_105_ok : checkSeat3Cert 105 105 72 70 5000 19 [5000, 6859, 7921, 9409, 10609, 12167, 14641, 24389, 68921, 279841, 524288] [(7, 3, (66 : ℤ), 3, (some (-44 : ℤ))), (31, 2, (124 : ℤ), 2, (some (14 : ℤ))), (43, 2, (131 : ℤ), 2, (some (21 : ℤ))), (47, 2, (123 : ℤ), 2, (some (13 : ℤ))), (67, 2, (126 : ℤ), 2, (some (16 : ℤ))), (71, 2, (114 : ℤ), 2, (some (4 : ℤ)))] false = true := by decide
private lemma s3_106_ok : checkSeat3Cert 106 106 72 72 5000 19 [5000, 6859, 9409, 10609, 12167, 15625, 28561, 83521, 357911, 524288] [(31, 2, (128 : ℤ), 2, (some (17 : ℤ))), (43, 2, (133 : ℤ), 2, (some (22 : ℤ))), (47, 2, (125 : ℤ), 2, (some (14 : ℤ))), (53, 2, (60 : ℤ), 2, (some (-51 : ℤ))), (67, 2, (129 : ℤ), 2, (some (18 : ℤ))), (71, 2, (117 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_107_ok : checkSeat3Cert 107 108 72 72 5000 20 [5000, 6889, 9409, 10609, 11449, 12167, 14641, 24389, 68921, 279841, 1030301, 1048576] [(31, 2, (128 : ℤ), 2, (some (18 : ℤ))), (41, 2, (137 : ℤ), 2, (some (27 : ℤ))), (43, 2, (133 : ℤ), 2, (some (23 : ℤ))), (47, 2, (125 : ℤ), 2, (some (15 : ℤ))), (53, 2, (98 : ℤ), 2, (some (-12 : ℤ))), (67, 2, (128 : ℤ), 2, (some (18 : ℤ))), (71, 2, (116 : ℤ), 2, (some (6 : ℤ)))] false = true := by decide
private lemma s3_108_ok : checkSeat3Cert 108 108 76 75 5000 20 [5000, 6859, 9409, 10609, 11449, 12167, 14641, 19683, 32768, 103823, 389017, 1048576] [(41, 2, (148 : ℤ), 2, (some (28 : ℤ))), (43, 2, (144 : ℤ), 2, (some (24 : ℤ))), (47, 2, (136 : ℤ), 2, (some (16 : ℤ))), (53, 2, (117 : ℤ), 2, (some (-3 : ℤ))), (67, 2, (149 : ℤ), 2, (some (29 : ℤ))), (71, 2, (137 : ℤ), 2, (some (17 : ℤ))), (73, 2, (131 : ℤ), 2, (some (11 : ℤ)))] false = true := by decide
private lemma s3_109_ok : checkSeat3Cert 109 110 76 76 5000 20 [5000, 7921, 10609, 11881, 14641, 24389, 68921, 279841, 1048576] [(31, 2, (152 : ℤ), 2, (some (32 : ℤ))), (41, 2, (149 : ℤ), 2, (some (29 : ℤ))), (43, 2, (145 : ℤ), 2, (some (25 : ℤ))), (47, 2, (137 : ℤ), 2, (some (17 : ℤ))), (53, 2, (118 : ℤ), 2, (some (-2 : ℤ))), (61, 2, (168 : ℤ), 2, (some (48 : ℤ))), (67, 2, (150 : ℤ), 2, (some (30 : ℤ))), (71, 2, (138 : ℤ), 2, (some (18 : ℤ))), (73, 2, (132 : ℤ), 2, (some (12 : ℤ)))] false = true := by decide
private lemma s3_110_ok : checkSeat3Cert 110 110 77 76 5000 20 [5000, 6889, 10201, 11881, 14641, 24389, 68921, 300763, 1048576] [(11, 2, (58 : ℤ), 2, (some (-63 : ℤ))), (41, 2, (151 : ℤ), 2, (some (30 : ℤ))), (43, 2, (147 : ℤ), 2, (some (26 : ℤ))), (47, 2, (139 : ℤ), 2, (some (18 : ℤ))), (53, 2, (122 : ℤ), 2, (some (1 : ℤ))), (67, 2, (153 : ℤ), 2, (some (32 : ℤ))), (71, 2, (141 : ℤ), 2, (some (20 : ℤ))), (73, 2, (135 : ℤ), 2, (some (14 : ℤ)))] false = true := by decide
private lemma s3_111_ok : checkSeat3Cert 111 111 78 78 5000 20 [5000, 6889, 10201, 11881, 14641, 24389, 68921, 300763, 1048576] [(37, 2, (54 : ℤ), 2, (some (-70 : ℤ))), (43, 2, (151 : ℤ), 2, (some (27 : ℤ))), (47, 2, (143 : ℤ), 2, (some (19 : ℤ))), (53, 2, (128 : ℤ), 2, (some (4 : ℤ))), (67, 2, (160 : ℤ), 2, (some (36 : ℤ))), (71, 2, (148 : ℤ), 2, (some (24 : ℤ))), (73, 2, (142 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_112_ok : checkSeat3Cert 112 112 78 78 5000 19 [5000, 7921, 10609, 12167, 14641, 24389, 78125, 357911, 524288] [(7, 3, (84 : ℤ), 3, (some (-39 : ℤ))), (37, 2, (100 : ℤ), 2, (some (-23 : ℤ))), (47, 2, (143 : ℤ), 2, (some (20 : ℤ))), (53, 2, (128 : ℤ), 2, (some (5 : ℤ))), (67, 2, (159 : ℤ), 2, (some (36 : ℤ))), (71, 2, (147 : ℤ), 2, (some (24 : ℤ))), (73, 2, (141 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide
private lemma s3_113_ok : checkSeat3Cert 113 114 78 78 5000 20 [5000, 7921, 11449, 12769, 14641, 16807, 28561, 79507, 357911, 1048576] [(37, 2, (101 : ℤ), 2, (some (-21 : ℤ))), (41, 2, (155 : ℤ), 2, (some (33 : ℤ))), (43, 2, (151 : ℤ), 2, (some (29 : ℤ))), (47, 2, (143 : ℤ), 2, (some (21 : ℤ))), (53, 2, (128 : ℤ), 2, (some (6 : ℤ))), (67, 2, (158 : ℤ), 2, (some (36 : ℤ))), (71, 2, (146 : ℤ), 2, (some (24 : ℤ))), (73, 2, (140 : ℤ), 2, (some (18 : ℤ)))] false = true := by decide

/-! ## Part 5: Stepping-Stone Prime Chains (`chain29`, `chain35`, `chain114`) & Track 2A Headline Theorems -/

private def ch29_0 : List ℕ := [53, 79, 107, 131, 157, 181, 199, 227, 251, 277, 293, 317, 337, 359, 383, 409, 433, 461, 487, 509, 523, 547, 571, 599, 619, 647, 673, 701, 727, 751, 773]
private lemma ch29_0_ok : checkPrimeChain 29 ch29_0 = true := by decide
private lemma prime_in_window_ch29 {n : ℕ} (hlo : 53 ≤ n) (hhi : n ≤ 773) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 29 := by
  exact checkPrimeChain_sound 29 (by decide) ch29_0 53 773 (by decide) rfl rfl ch29_0_ok n (by omega) hhi

private def ch35_0 : List ℕ := [67, 101, 131, 163, 197, 229, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103, 1129]
private lemma ch35_0_ok : checkPrimeChain 35 ch35_0 = true := by decide
private def ch35_1 : List ℕ := [1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131]
private lemma ch35_1_ok : checkPrimeChain 35 ch35_1 = true := by decide
private def ch35_2 : List ℕ := [2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2621, 2647, 2677, 2711, 2741, 2767, 2801, 2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3083, 3109]
private lemma ch35_2_ok : checkPrimeChain 35 ch35_2 = true := by decide
private def ch35_3 : List ℕ := [3109, 3137, 3169, 3203, 3229, 3259, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3467, 3499, 3533, 3559, 3593, 3623, 3643, 3677, 3709, 3739, 3769, 3803, 3833, 3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091, 4111]
private lemma ch35_3_ok : checkPrimeChain 35 ch35_3 = true := by decide
private def ch35_4 : List ℕ := [4111, 4139, 4159, 4177, 4211, 4243, 4273, 4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517, 4549, 4583, 4603, 4637, 4663, 4691, 4723, 4751, 4783, 4817, 4831, 4861, 4889, 4919, 4951, 4973, 5003]
private lemma ch35_4_ok : checkPrimeChain 35 ch35_4 = true := by decide
private lemma prime_in_window_ch35 {n : ℕ} (hlo : 67 ≤ n) (hhi : n ≤ 5003) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 35 := by
  if h0 : n ≤ 1129 then
    exact checkPrimeChain_sound 35 (by decide) ch35_0 67 1129 (by decide) rfl rfl ch35_0_ok n (by omega) h0
  else if h1 : n ≤ 2131 then
    exact checkPrimeChain_sound 35 (by decide) ch35_1 1129 2131 (by decide) rfl rfl ch35_1_ok n (by omega) h1
  else if h2 : n ≤ 3109 then
    exact checkPrimeChain_sound 35 (by decide) ch35_2 2131 3109 (by decide) rfl rfl ch35_2_ok n (by omega) h2
  else if h3 : n ≤ 4111 then
    exact checkPrimeChain_sound 35 (by decide) ch35_3 3109 4111 (by decide) rfl rfl ch35_3_ok n (by omega) h3
  else
    exact checkPrimeChain_sound 35 (by decide) ch35_4 4111 5003 (by decide) rfl rfl ch35_4_ok n (by omega) hhi

private def ch114_0 : List ℕ := [227, 337, 449, 563, 677, 787, 887, 997, 1109, 1223, 1327, 1439, 1553, 1667, 1777, 1889, 2003, 2113, 2221, 2333, 2447, 2557, 2671, 2777, 2887, 3001, 3109, 3221, 3331, 3433, 3547, 3659, 3769, 3881, 3989, 4099]
private lemma ch114_0_ok : checkPrimeChain 114 ch114_0 = true := by decide
private def ch114_1 : List ℕ := [4099, 4211, 4297, 4409, 4523, 4637, 4751, 4861, 4973, 5087, 5197, 5309, 5419, 5531, 5641, 5749, 5861, 5953, 6067, 6173, 6287, 6397, 6491, 6599, 6709, 6823, 6917, 7027, 7129, 7243, 7351, 7459, 7573, 7687, 7793, 7907]
private lemma ch114_1_ok : checkPrimeChain 114 ch114_1 = true := by decide
private def ch114_2 : List ℕ := [7907, 8017, 8123, 8237, 8329, 8443, 8543, 8647, 8761, 8867, 8971, 9067, 9181, 9293, 9403, 9511, 9623, 9733, 9839, 9949, 10061, 10169, 10273, 10369, 10477, 10589, 10691, 10799, 10909, 11003, 11117, 11213, 11321, 11423, 11527, 11633]
private lemma ch114_2_ok : checkPrimeChain 114 ch114_2 = true := by decide
private def ch114_3 : List ℕ := [11633, 11743, 11839, 11953, 12049, 12163, 12277, 12391, 12503, 12613, 12721, 12829, 12941, 13049, 13163, 13267, 13381, 13487, 13597, 13711, 13807, 13921, 14033, 14143, 14251, 14347, 14461, 14563, 14669, 14783, 14897, 14983, 15091, 15199, 15313, 15427]
private lemma ch114_3_ok : checkPrimeChain 114 ch114_3 = true := by decide
private def ch114_4 : List ℕ := [15427, 15541, 15649, 15761, 15859, 15973, 16087, 16193, 16301, 16411, 16519, 16633, 16747, 16843, 16943, 17053, 17167, 17257, 17359, 17471, 17581, 17683, 17791, 17903, 18013, 18127, 18233, 18341, 18451, 18553, 18661, 18773, 18869, 18979, 19087, 19183]
private lemma ch114_4_ok : checkPrimeChain 114 ch114_4 = true := by decide
private def ch114_5 : List ℕ := [19183, 19289, 19403, 19507, 19609, 19717, 19819, 19927, 20029, 20143, 20249, 20359, 20443, 20551, 20663, 20773, 20887, 21001, 21107, 21221, 21323, 21433, 21529, 21617, 21727, 21841, 21943, 22051, 22159, 22273, 22381, 22483, 22573, 22679, 22787, 22901]
private lemma ch114_5_ok : checkPrimeChain 114 ch114_5 = true := by decide
private def ch114_6 : List ℕ := [22901, 23011, 23117, 23227, 23339, 23447, 23561, 23671, 23773, 23887, 24001, 24113, 24223, 24337, 24443, 24551, 24659, 24767, 24877, 24989, 25097, 25189, 25303, 25411, 25523, 25633, 25747, 25849, 25951, 26053, 26161, 26267, 26371, 26479, 26591, 26701]
private lemma ch114_6_ok : checkPrimeChain 114 ch114_6 = true := by decide
private def ch114_7 : List ℕ := [26701, 26813, 26927, 27031, 27143, 27253, 27367, 27481, 27583, 27697, 27809, 27919, 28031, 28123, 28229, 28319, 28433, 28547, 28661, 28771, 28879, 28979, 29077, 29191, 29303, 29411, 29501, 29611, 29723, 29837, 29947, 30059, 30169, 30271, 30367, 30469]
private lemma ch114_7_ok : checkPrimeChain 114 ch114_7 = true := by decide
private def ch114_8 : List ℕ := [30469, 30577, 30689, 30803, 30911, 31019, 31123, 31237, 31337, 31397, 31511, 31607, 31721, 31817, 31907, 32009, 32119, 32233, 32341, 32443, 32537, 32647, 32749, 32843, 32957, 33071, 33181, 33289, 33403, 33503, 33617, 33721, 33829, 33941, 34039, 34147]
private lemma ch114_8_ok : checkPrimeChain 114 ch114_8 = true := by decide
private def ch114_9 : List ℕ := [34147, 34261, 34369, 34483, 34591, 34703, 34807, 34919, 35027, 35141, 35251, 35363, 35461, 35573, 35677, 35771, 35879, 35993, 36107, 36217, 36319, 36433, 36541, 36653, 36767, 36877, 36979, 37087, 37201, 37313, 37423, 37537, 37649, 37747, 37861, 37967]
private lemma ch114_9_ok : checkPrimeChain 114 ch114_9 = true := by decide
private def ch114_10 : List ℕ := [37967, 38069, 38183, 38287, 38393, 38501, 38611, 38723, 38833, 38933, 39047, 39161, 39251, 39359, 39461, 39569, 39679, 39791, 39901, 40013, 40127, 40241, 40351, 40459, 40559, 40639, 40751, 40853, 40961, 41057, 41161, 41269, 41381, 41491, 41603, 41687]
private lemma ch114_10_ok : checkPrimeChain 114 ch114_10 = true := by decide
private def ch114_11 : List ℕ := [41687, 41801, 41911, 42023]
private lemma ch114_11_ok : checkPrimeChain 114 ch114_11 = true := by decide
private lemma prime_in_window_ch114 {n : ℕ} (hlo : 227 ≤ n) (hhi : n ≤ 42023) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 114 := by
  if h0 : n ≤ 4099 then
    exact checkPrimeChain_sound 114 (by decide) ch114_0 227 4099 (by decide) rfl rfl ch114_0_ok n (by omega) h0
  else if h1 : n ≤ 7907 then
    exact checkPrimeChain_sound 114 (by decide) ch114_1 4099 7907 (by decide) rfl rfl ch114_1_ok n (by omega) h1
  else if h2 : n ≤ 11633 then
    exact checkPrimeChain_sound 114 (by decide) ch114_2 7907 11633 (by decide) rfl rfl ch114_2_ok n (by omega) h2
  else if h3 : n ≤ 15427 then
    exact checkPrimeChain_sound 114 (by decide) ch114_3 11633 15427 (by decide) rfl rfl ch114_3_ok n (by omega) h3
  else if h4 : n ≤ 19183 then
    exact checkPrimeChain_sound 114 (by decide) ch114_4 15427 19183 (by decide) rfl rfl ch114_4_ok n (by omega) h4
  else if h5 : n ≤ 22901 then
    exact checkPrimeChain_sound 114 (by decide) ch114_5 19183 22901 (by decide) rfl rfl ch114_5_ok n (by omega) h5
  else if h6 : n ≤ 26701 then
    exact checkPrimeChain_sound 114 (by decide) ch114_6 22901 26701 (by decide) rfl rfl ch114_6_ok n (by omega) h6
  else if h7 : n ≤ 30469 then
    exact checkPrimeChain_sound 114 (by decide) ch114_7 26701 30469 (by decide) rfl rfl ch114_7_ok n (by omega) h7
  else if h8 : n ≤ 34147 then
    exact checkPrimeChain_sound 114 (by decide) ch114_8 30469 34147 (by decide) rfl rfl ch114_8_ok n (by omega) h8
  else if h9 : n ≤ 37967 then
    exact checkPrimeChain_sound 114 (by decide) ch114_9 34147 37967 (by decide) rfl rfl ch114_9_ok n (by omega) h9
  else if h10 : n ≤ 41687 then
    exact checkPrimeChain_sound 114 (by decide) ch114_10 37967 41687 (by decide) rfl rfl ch114_10_ok n (by omega) h10
  else
    exact checkPrimeChain_sound 114 (by decide) ch114_11 41687 42023 (by decide) rfl rfl ch114_11_ok n (by omega) hhi

theorem erdos_699_strict_114_to_1799 :
    ∀ n i j : ℕ, 114 ≤ i → i ≤ 1799 → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi114 hi1799 hij hjn
  by_contra hno; push Not at hno
  have hce : IsCounterexampleAt (i + 1) n i j := ⟨by omega, hij, hjn, fun p hp hge => hno p hp (by omega)⟩
  by_cases hn42k : n < 42000
  · obtain ⟨p, hp, hpn, hgap⟩ := prime_in_window_ch114 (n := n) (by omega) (by omega)
    exact L2_4_no_prime_in_interval hce le_rfl p hp (by omega) hpn
  · push Not at hn42k
    if hb0 : i ≤ 118 then
      exact block_cert_sound blk_0_ok n i j (by omega) hb0 hn42k hce
    else if hb1 : i ≤ 124 then
      exact block_cert_sound blk_1_ok n i j (by omega) hb1 hn42k hce
    else if hb2 : i ≤ 133 then
      exact block_cert_sound blk_2_ok n i j (by omega) hb2 hn42k hce
    else if hb3 : i ≤ 145 then
      exact block_cert_sound blk_3_ok n i j (by omega) hb3 hn42k hce
    else if hb4 : i ≤ 154 then
      exact block_cert_sound blk_4_ok n i j (by omega) hb4 hn42k hce
    else if hb5 : i ≤ 162 then
      exact block_cert_sound blk_5_ok n i j (by omega) hb5 hn42k hce
    else if hb6 : i ≤ 166 then
      exact block_cert_sound blk_6_ok n i j (by omega) hb6 hn42k hce
    else if hb7 : i ≤ 169 then
      exact block_cert_sound blk_7_ok n i j (by omega) hb7 hn42k hce
    else if hb8 : i ≤ 172 then
      exact block_cert_sound blk_8_ok n i j (by omega) hb8 hn42k hce
    else if hb9 : i ≤ 178 then
      exact block_cert_sound blk_9_ok n i j (by omega) hb9 hn42k hce
    else if hb10 : i ≤ 190 then
      exact block_cert_sound blk_10_ok n i j (by omega) hb10 hn42k hce
    else if hb11 : i ≤ 196 then
      exact block_cert_sound blk_11_ok n i j (by omega) hb11 hn42k hce
    else if hb12 : i ≤ 198 then
      exact block_cert_sound blk_12_ok n i j (by omega) hb12 hn42k hce
    else if hb13 : i ≤ 205 then
      exact block_cert_sound blk_13_ok n i j (by omega) hb13 hn42k hce
    else if hb14 : i ≤ 223 then
      exact block_cert_sound blk_14_ok n i j (by omega) hb14 hn42k hce
    else if hb15 : i ≤ 240 then
      exact block_cert_sound blk_15_ok n i j (by omega) hb15 hn42k hce
    else if hb16 : i ≤ 262 then
      exact block_cert_sound blk_16_ok n i j (by omega) hb16 hn42k hce
    else if hb17 : i ≤ 286 then
      exact block_cert_sound blk_17_ok n i j (by omega) hb17 hn42k hce
    else if hb18 : i ≤ 334 then
      exact block_cert_sound blk_18_ok n i j (by omega) hb18 hn42k hce
    else if hb19 : i ≤ 396 then
      exact block_cert_sound blk_19_ok n i j (by omega) hb19 hn42k hce
    else if hb20 : i ≤ 486 then
      exact block_cert_sound blk_20_ok n i j (by omega) hb20 hn42k hce
    else if hb21 : i ≤ 628 then
      exact block_cert_sound blk_21_ok n i j (by omega) hb21 hn42k hce
    else if hb22 : i ≤ 858 then
      exact block_cert_sound blk_22_ok n i j (by omega) hb22 hn42k hce
    else if hb23 : i ≤ 1240 then
      exact block_cert_sound blk_23_ok n i j (by omega) hb23 hn42k hce
    else
      exact block_cert_sound blk_24_ok n i j (by omega) hi1799 hn42k hce

private lemma close_seat3_i {i B La Lb N_cert b : ℕ} {grid : List ℕ}
    {lvlMeta : List (ℕ × ℕ × ℤ × ℕ × Option ℤ)} {useJoint29 : Bool}
    (hchk : checkSeat3Cert i B La Lb N_cert b grid lvlMeta useJoint29 = true)
    (hi1 : 1 ≤ i) (hB_le : B ≤ i + 1)
    (hsmall : ∀ n, 2 * i + 2 ≤ n → n < N_cert → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i) :
    ∀ n j : ℕ, i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n j hij hjn
  by_contra hno; push Not at hno
  have hce : IsCounterexampleAt B n i j := ⟨hi1, hij, hjn, hno⟩
  by_cases hlt : n < N_cert
  · obtain ⟨p, hp, hpn, hgap⟩ := hsmall n (by omega) hlt
    exact L2_4_no_prime_in_interval hce hB_le p hp (by omega) hpn
  · exact seat3_cert_sound hchk n j (by omega) hce

private lemma weak_to_strict_of_not_prime {n i j : ℕ} (hnp : ¬ i.Prime)
    (h : ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  rcases h with ⟨p, hp, hle, hdvd⟩
  refine ⟨p, hp, ?_, hdvd⟩
  by_contra hnot
  have heq : p = i := by omega
  subst heq; exact hnp hp

private lemma not_prime_of_mul {k a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : k = a * b) : ¬ k.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, h⟩ with rfl | rfl <;> nlinarith

private lemma strict_to_weak {n i j : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  rcases h with ⟨p, hp, hlt, hdvd⟩
  exact ⟨p, hp, by omega, hdvd⟩

private lemma close_29_weak : ∀ n j : ℕ, 29 < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 29) (Nat.choose n j) :=
  close_seat3_i s3_29_ok (by omega) (by omega) fun n h1 h2 => prime_in_window_ch29 (n := n) (by omega) (by omega)

private lemma close_weak_35_54 {n i j : ℕ} (hlo : 35 ≤ i) (hhi : i ≤ 54) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h35 : i = 35 then subst h35; exact close_seat3_i s3_35_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h36 : i = 36 then subst h36; exact close_seat3_i s3_36_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h37 : i = 37 then subst h37; exact close_seat3_i s3_37_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h38 : i = 38 then subst h38; exact close_seat3_i s3_38_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h39 : i = 39 then subst h39; exact close_seat3_i s3_39_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h40 : i = 40 then subst h40; exact close_seat3_i s3_40_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h41 : i = 41 then subst h41; exact strict_to_weak (close_seat3_i s3_41_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h42 : i = 42 then subst h42; exact close_seat3_i s3_42_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h43 : i = 43 then subst h43; exact close_seat3_i s3_43_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h44 : i = 44 then subst h44; exact close_seat3_i s3_44_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h45 : i = 45 then subst h45; exact close_seat3_i s3_45_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h46 : i = 46 then subst h46; exact close_seat3_i s3_46_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h47 : i = 47 then subst h47; exact strict_to_weak (close_seat3_i s3_47_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h48 : i = 48 then subst h48; exact close_seat3_i s3_48_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h49 : i = 49 then subst h49; exact close_seat3_i s3_49_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h50 : i = 50 then subst h50; exact close_seat3_i s3_50_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h51 : i = 51 then subst h51; exact close_seat3_i s3_51_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h52 : i = 52 then subst h52; exact close_seat3_i s3_52_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h53 : i = 53 then subst h53; exact strict_to_weak (close_seat3_i s3_53_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else have h54 : i = 54 := (by omega); subst h54; exact close_seat3_i s3_54_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn

private lemma close_weak_55_74 {n i j : ℕ} (hlo : 55 ≤ i) (hhi : i ≤ 74) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h55 : i = 55 then subst h55; exact close_seat3_i s3_55_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h56 : i = 56 then subst h56; exact close_seat3_i s3_56_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h57 : i = 57 then subst h57; exact close_seat3_i s3_57_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h58 : i = 58 then subst h58; exact close_seat3_i s3_58_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h59 : i = 59 then subst h59; exact strict_to_weak (close_seat3_i s3_59_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h60 : i = 60 then subst h60; exact close_seat3_i s3_60_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h61 : i = 61 then subst h61; exact strict_to_weak (close_seat3_i s3_61_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h62 : i = 62 then subst h62; exact close_seat3_i s3_62_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h63 : i = 63 then subst h63; exact close_seat3_i s3_63_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h64 : i = 64 then subst h64; exact close_seat3_i s3_64_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h65 : i = 65 then subst h65; exact close_seat3_i s3_65_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h66 : i = 66 then subst h66; exact close_seat3_i s3_66_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h67 : i = 67 then subst h67; exact strict_to_weak (close_seat3_i s3_67_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h68 : i = 68 then subst h68; exact close_seat3_i s3_68_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h69 : i = 69 then subst h69; exact close_seat3_i s3_69_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h70 : i = 70 then subst h70; exact close_seat3_i s3_70_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h71 : i = 71 then subst h71; exact strict_to_weak (close_seat3_i s3_71_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h72 : i = 72 then subst h72; exact close_seat3_i s3_72_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h73 : i = 73 then subst h73; exact strict_to_weak (close_seat3_i s3_73_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else have h74 : i = 74 := (by omega); subst h74; exact close_seat3_i s3_74_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn

private lemma close_weak_75_94 {n i j : ℕ} (hlo : 75 ≤ i) (hhi : i ≤ 94) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h75 : i = 75 then subst h75; exact close_seat3_i s3_75_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h76 : i = 76 then subst h76; exact close_seat3_i s3_76_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h77 : i = 77 then subst h77; exact close_seat3_i s3_77_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h78 : i = 78 then subst h78; exact close_seat3_i s3_78_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h79 : i = 79 then subst h79; exact strict_to_weak (close_seat3_i s3_79_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h80 : i = 80 then subst h80; exact close_seat3_i s3_80_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h81 : i = 81 then subst h81; exact close_seat3_i s3_81_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h82 : i = 82 then subst h82; exact close_seat3_i s3_82_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h83 : i = 83 then subst h83; exact strict_to_weak (close_seat3_i s3_83_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h84 : i = 84 then subst h84; exact close_seat3_i s3_84_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h85 : i = 85 then subst h85; exact close_seat3_i s3_85_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h86 : i = 86 then subst h86; exact close_seat3_i s3_86_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h87 : i = 87 then subst h87; exact close_seat3_i s3_87_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h88 : i = 88 then subst h88; exact close_seat3_i s3_88_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h89 : i = 89 then subst h89; exact strict_to_weak (close_seat3_i s3_89_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h90 : i = 90 then subst h90; exact close_seat3_i s3_90_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h91 : i = 91 then subst h91; exact close_seat3_i s3_91_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h92 : i = 92 then subst h92; exact close_seat3_i s3_92_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h93 : i = 93 then subst h93; exact close_seat3_i s3_93_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else have h94 : i = 94 := (by omega); subst h94; exact close_seat3_i s3_94_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn

private lemma close_weak_95_113 {n i j : ℕ} (hlo : 95 ≤ i) (hhi : i ≤ 113) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h95 : i = 95 then subst h95; exact close_seat3_i s3_95_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h96 : i = 96 then subst h96; exact close_seat3_i s3_96_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h97 : i = 97 then subst h97; exact strict_to_weak (close_seat3_i s3_97_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h98 : i = 98 then subst h98; exact close_seat3_i s3_98_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h99 : i = 99 then subst h99; exact close_seat3_i s3_99_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h100 : i = 100 then subst h100; exact close_seat3_i s3_100_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h101 : i = 101 then subst h101; exact strict_to_weak (close_seat3_i s3_101_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h102 : i = 102 then subst h102; exact close_seat3_i s3_102_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h103 : i = 103 then subst h103; exact strict_to_weak (close_seat3_i s3_103_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h104 : i = 104 then subst h104; exact close_seat3_i s3_104_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h105 : i = 105 then subst h105; exact close_seat3_i s3_105_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h106 : i = 106 then subst h106; exact close_seat3_i s3_106_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h107 : i = 107 then subst h107; exact strict_to_weak (close_seat3_i s3_107_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h108 : i = 108 then subst h108; exact close_seat3_i s3_108_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h109 : i = 109 then subst h109; exact strict_to_weak (close_seat3_i s3_109_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h110 : i = 110 then subst h110; exact close_seat3_i s3_110_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h111 : i = 111 then subst h111; exact close_seat3_i s3_111_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h112 : i = 112 then subst h112; exact close_seat3_i s3_112_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else have h113 : i = 113 := (by omega); subst h113; exact strict_to_weak (close_seat3_i s3_113_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)

private lemma close_strict_35_54 {n i j : ℕ} (hlo : 35 ≤ i) (hhi : i ≤ 54) (hne37 : i ≠ 37) (hne43 : i ≠ 43) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h35 : i = 35 then subst h35; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 5) (b := 7) (by decide) (by decide) rfl) (close_seat3_i s3_35_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h36 : i = 36 then subst h36; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 18) (by decide) (by decide) rfl) (close_seat3_i s3_36_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h37 : i = 37 then omega
  else if h38 : i = 38 then subst h38; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 19) (by decide) (by decide) rfl) (close_seat3_i s3_38_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h39 : i = 39 then subst h39; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 13) (by decide) (by decide) rfl) (close_seat3_i s3_39_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h40 : i = 40 then subst h40; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 20) (by decide) (by decide) rfl) (close_seat3_i s3_40_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h41 : i = 41 then subst h41; exact close_seat3_i s3_41_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h42 : i = 42 then subst h42; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 21) (by decide) (by decide) rfl) (close_seat3_i s3_42_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h43 : i = 43 then omega
  else if h44 : i = 44 then subst h44; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 22) (by decide) (by decide) rfl) (close_seat3_i s3_44_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h45 : i = 45 then subst h45; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 15) (by decide) (by decide) rfl) (close_seat3_i s3_45_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h46 : i = 46 then subst h46; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 23) (by decide) (by decide) rfl) (close_seat3_i s3_46_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h47 : i = 47 then subst h47; exact close_seat3_i s3_47_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h48 : i = 48 then subst h48; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 24) (by decide) (by decide) rfl) (close_seat3_i s3_48_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h49 : i = 49 then subst h49; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 7) (b := 7) (by decide) (by decide) rfl) (close_seat3_i s3_49_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h50 : i = 50 then subst h50; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 25) (by decide) (by decide) rfl) (close_seat3_i s3_50_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h51 : i = 51 then subst h51; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 17) (by decide) (by decide) rfl) (close_seat3_i s3_51_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h52 : i = 52 then subst h52; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 26) (by decide) (by decide) rfl) (close_seat3_i s3_52_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h53 : i = 53 then subst h53; exact close_seat3_i s3_53_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else have h54 : i = 54 := (by omega); subst h54; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 27) (by decide) (by decide) rfl) (close_seat3_i s3_54_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)

private lemma close_strict_55_74 {n i j : ℕ} (hlo : 55 ≤ i) (hhi : i ≤ 74) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h55 : i = 55 then subst h55; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 5) (b := 11) (by decide) (by decide) rfl) (close_seat3_i s3_55_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h56 : i = 56 then subst h56; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 28) (by decide) (by decide) rfl) (close_seat3_i s3_56_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h57 : i = 57 then subst h57; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 19) (by decide) (by decide) rfl) (close_seat3_i s3_57_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h58 : i = 58 then subst h58; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 29) (by decide) (by decide) rfl) (close_seat3_i s3_58_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h59 : i = 59 then subst h59; exact close_seat3_i s3_59_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h60 : i = 60 then subst h60; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 30) (by decide) (by decide) rfl) (close_seat3_i s3_60_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h61 : i = 61 then subst h61; exact close_seat3_i s3_61_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h62 : i = 62 then subst h62; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 31) (by decide) (by decide) rfl) (close_seat3_i s3_62_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h63 : i = 63 then subst h63; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 21) (by decide) (by decide) rfl) (close_seat3_i s3_63_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h64 : i = 64 then subst h64; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 32) (by decide) (by decide) rfl) (close_seat3_i s3_64_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h65 : i = 65 then subst h65; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 5) (b := 13) (by decide) (by decide) rfl) (close_seat3_i s3_65_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h66 : i = 66 then subst h66; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 33) (by decide) (by decide) rfl) (close_seat3_i s3_66_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h67 : i = 67 then subst h67; exact close_seat3_i s3_67_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h68 : i = 68 then subst h68; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 34) (by decide) (by decide) rfl) (close_seat3_i s3_68_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h69 : i = 69 then subst h69; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 23) (by decide) (by decide) rfl) (close_seat3_i s3_69_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h70 : i = 70 then subst h70; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 35) (by decide) (by decide) rfl) (close_seat3_i s3_70_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h71 : i = 71 then subst h71; exact close_seat3_i s3_71_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h72 : i = 72 then subst h72; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 36) (by decide) (by decide) rfl) (close_seat3_i s3_72_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h73 : i = 73 then subst h73; exact close_seat3_i s3_73_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else have h74 : i = 74 := (by omega); subst h74; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 37) (by decide) (by decide) rfl) (close_seat3_i s3_74_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)

private lemma close_strict_75_94 {n i j : ℕ} (hlo : 75 ≤ i) (hhi : i ≤ 94) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h75 : i = 75 then subst h75; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 25) (by decide) (by decide) rfl) (close_seat3_i s3_75_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h76 : i = 76 then subst h76; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 38) (by decide) (by decide) rfl) (close_seat3_i s3_76_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h77 : i = 77 then subst h77; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 7) (b := 11) (by decide) (by decide) rfl) (close_seat3_i s3_77_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h78 : i = 78 then subst h78; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 39) (by decide) (by decide) rfl) (close_seat3_i s3_78_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h79 : i = 79 then subst h79; exact close_seat3_i s3_79_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h80 : i = 80 then subst h80; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 40) (by decide) (by decide) rfl) (close_seat3_i s3_80_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h81 : i = 81 then subst h81; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 27) (by decide) (by decide) rfl) (close_seat3_i s3_81_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h82 : i = 82 then subst h82; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 41) (by decide) (by decide) rfl) (close_seat3_i s3_82_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h83 : i = 83 then subst h83; exact close_seat3_i s3_83_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h84 : i = 84 then subst h84; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 42) (by decide) (by decide) rfl) (close_seat3_i s3_84_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h85 : i = 85 then subst h85; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 5) (b := 17) (by decide) (by decide) rfl) (close_seat3_i s3_85_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h86 : i = 86 then subst h86; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 43) (by decide) (by decide) rfl) (close_seat3_i s3_86_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h87 : i = 87 then subst h87; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 29) (by decide) (by decide) rfl) (close_seat3_i s3_87_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h88 : i = 88 then subst h88; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 44) (by decide) (by decide) rfl) (close_seat3_i s3_88_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h89 : i = 89 then subst h89; exact close_seat3_i s3_89_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h90 : i = 90 then subst h90; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 45) (by decide) (by decide) rfl) (close_seat3_i s3_90_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h91 : i = 91 then subst h91; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 7) (b := 13) (by decide) (by decide) rfl) (close_seat3_i s3_91_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h92 : i = 92 then subst h92; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 46) (by decide) (by decide) rfl) (close_seat3_i s3_92_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h93 : i = 93 then subst h93; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 31) (by decide) (by decide) rfl) (close_seat3_i s3_93_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else have h94 : i = 94 := (by omega); subst h94; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 47) (by decide) (by decide) rfl) (close_seat3_i s3_94_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)

private lemma close_strict_95_113 {n i j : ℕ} (hlo : 95 ≤ i) (hhi : i ≤ 113) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  if h95 : i = 95 then subst h95; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 5) (b := 19) (by decide) (by decide) rfl) (close_seat3_i s3_95_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h96 : i = 96 then subst h96; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 48) (by decide) (by decide) rfl) (close_seat3_i s3_96_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h97 : i = 97 then subst h97; exact close_seat3_i s3_97_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h98 : i = 98 then subst h98; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 49) (by decide) (by decide) rfl) (close_seat3_i s3_98_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h99 : i = 99 then subst h99; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 33) (by decide) (by decide) rfl) (close_seat3_i s3_99_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h100 : i = 100 then subst h100; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 50) (by decide) (by decide) rfl) (close_seat3_i s3_100_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h101 : i = 101 then subst h101; exact close_seat3_i s3_101_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h102 : i = 102 then subst h102; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 51) (by decide) (by decide) rfl) (close_seat3_i s3_102_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h103 : i = 103 then subst h103; exact close_seat3_i s3_103_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h104 : i = 104 then subst h104; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 52) (by decide) (by decide) rfl) (close_seat3_i s3_104_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h105 : i = 105 then subst h105; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 35) (by decide) (by decide) rfl) (close_seat3_i s3_105_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h106 : i = 106 then subst h106; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 53) (by decide) (by decide) rfl) (close_seat3_i s3_106_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h107 : i = 107 then subst h107; exact close_seat3_i s3_107_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h108 : i = 108 then subst h108; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 54) (by decide) (by decide) rfl) (close_seat3_i s3_108_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h109 : i = 109 then subst h109; exact close_seat3_i s3_109_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn
  else if h110 : i = 110 then subst h110; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 55) (by decide) (by decide) rfl) (close_seat3_i s3_110_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h111 : i = 111 then subst h111; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 3) (b := 37) (by decide) (by decide) rfl) (close_seat3_i s3_111_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else if h112 : i = 112 then subst h112; exact weak_to_strict_of_not_prime (not_prime_of_mul (a := 2) (b := 56) (by decide) (by decide) rfl) (close_seat3_i s3_112_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn)
  else have h113 : i = 113 := (by omega); subst h113; exact close_seat3_i s3_113_ok (by omega) (by omega) (fun m h1 h2 => by obtain ⟨p, hp, hpm, hgap⟩ := prime_in_window_ch35 (n := m) (by omega) (by omega); exact ⟨p, hp, hpm, by omega⟩) n j hij hjn

/-- **Track 2A Headline Theorem (Weak `erdos_699`, 100% Unconditional Pure Stock-Mathlib):**
For `i = 29` and ALL `35 ≤ i ≤ 1799`, every `(n, i, j)` with `1 ≤ i < j ≤ n / 2` has a prime
`p ≥ i` dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`. ZERO PNT assumptions! -/
theorem erdos_699_of_29_or_35_to_1799 :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → (i = 29 ∨ (35 ≤ i ∧ i ≤ 1799)) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j _ hij hjn hrange
  rcases hrange with rfl | ⟨h35, h1799⟩
  · exact close_29_weak n j hij hjn
  · if h54 : i ≤ 54 then exact close_weak_35_54 h35 h54 hij hjn
    else if h74 : i ≤ 74 then exact close_weak_55_74 (by omega) h74 hij hjn
    else if h94 : i ≤ 94 then exact close_weak_75_94 (by omega) h94 hij hjn
    else if h113 : i ≤ 113 then exact close_weak_95_113 (by omega) h113 hij hjn
    else exact strict_to_weak (erdos_699_strict_114_to_1799 n i j (by omega) h1799 hij hjn)

/-- **Track 2A Headline Theorem (Strict `erdos_szekeres_strengthening`, 100% Unconditional Pure Stock-Mathlib):**
For ALL `44 ≤ i ≤ 1799` plus `{35, 36, 38, 39, 40, 41, 42}`, every `(n, i, j)` with
`1 ≤ i < j ≤ n / 2` has a prime `p > i` dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`.
ZERO PNT assumptions! -/
theorem erdos_699_strict_of_44_to_1799 :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
      ((44 ≤ i ∧ i ≤ 1799) ∨ i = 35 ∨ i = 36 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42) →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j _ hij hjn hrange
  have hbound : 35 ≤ i ∧ i ≤ 1799 ∧ i ≠ 37 ∧ i ≠ 43 := by omega
  rcases hbound with ⟨h35, h1799, hne37, hne43⟩
  if h54 : i ≤ 54 then exact close_strict_35_54 h35 h54 hne37 hne43 hij hjn
  else if h74 : i ≤ 74 then exact close_strict_55_74 (by omega) h74 hij hjn
  else if h94 : i ≤ 94 then exact close_strict_75_94 (by omega) h94 hij hjn
  else if h113 : i ≤ 113 then exact close_strict_95_113 (by omega) h113 hij hjn
  else exact erdos_699_strict_114_to_1799 n i j (by omega) h1799 hij hjn

end Erdos699Track2
