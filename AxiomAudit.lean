/-
Copyright 2026 Chris Hunt. Licensed under the Apache License, Version 2.0.
-/
module

public import Solution
public import SolutionTail
public import Erdos699Track2A
public import Erdos699Track2B

/-!
Prints the axioms used by all four Palomar-compared theorems (`Solution`, `SolutionTail`) and
all 24 headline lemmas across `Erdos699Track2A` and `Erdos699Track2B`.
Expected output for each: only a subset of `[propext, Classical.choice, Quot.sound]`.
-/

-- Compared Entry 1 (Track 2A, 100% unconditional)
#print axioms Erdos699.erdos_699.variants.of_29_or_35_to_1799
#print axioms Erdos699.erdos_szekeres_strengthening.variants.of_44_to_1799

-- Compared Entry 2 (Track 2B, full infinite tail under 4 explicit PNT bounds)
#print axioms Erdos699.erdos_699.variants.of_29_or_ge_35_of_explicit_pnt
#print axioms Erdos699.erdos_szekeres_strengthening.variants.of_ge_44_of_explicit_pnt

-- Supporting headline theorems (Track 2A, 100% unconditional)
#print axioms Erdos699Track2.robbins_log_factorial_le
#print axioms Erdos699Track2.superfactorial_log_ge
#print axioms Erdos699Track2.prime_of_isPrimeFast
#print axioms Erdos699Track2.checkPrimeChain_sound
#print axioms Erdos699Track2.L2_4_prime_in_interval_dvd_gcd
#print axioms Erdos699Track2.L2_4_no_prime_in_interval
#print axioms Erdos699Track2.L2_1_barycentric_cell
#print axioms Erdos699Track2.L2_2_master_triangle_divisibility
#print axioms Erdos699Track2.L3_1_three_way_coupled_nat
#print axioms Erdos699Track2.L3_1_three_way_coupled_log
#print axioms Erdos699Track2.L3_2_legendre_expansion
#print axioms Erdos699Track2.L3_2_level1_annihilation
#print axioms Erdos699Track2.L3_2_psiP_le_of_level1_annihilation
#print axioms Erdos699Track2.L3_3_profile_bound
#print axioms Erdos699Track2.L3_3_phiP_linear
#print axioms Erdos699Track2.L2_5_general_phi_lb
#print axioms Erdos699Track2.erdos_699_strict_114_to_1799
#print axioms Erdos699Track2.erdos_699_of_29_or_35_to_1799
#print axioms Erdos699Track2.erdos_699_strict_of_44_to_1799

-- Supporting headline theorems (Track 2B, analytic tail)
#print axioms Erdos699Track2.L2_5_R_lb_ge_1800
#print axioms Erdos699Track2.L2_5_phi_lb_1800
#print axioms Erdos699Track2.L2_6_analytic_tail_closure
#print axioms Erdos699Track2.erdos_699_of_29_or_ge_35_of_explicit_pnt
#print axioms Erdos699Track2.erdos_699_strict_of_ge_44_of_explicit_pnt
