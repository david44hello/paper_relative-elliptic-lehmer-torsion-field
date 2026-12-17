-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The multiplicative case of (8). We work with the absolute values of a
common number field, which already incorporate the local multiplicities at
the finite places. The permutation expansion costs at most N log N at
each archimedean embedding, sufficient in place of Hadamard's estimate. -/

public section
noncomputable section
namespace RelEllLehmer
open Real Matrix Finset NumberField Function

namespace Discrepancy

variable {K : Type*} [Field K] {N : ℕ} (x : Fin N → K)
private def scale (v : AbsoluteValue K ℝ) : ℝ :=
  ∏ i, (max 1 (v (x i)))^(N-1)

private lemma scale_pos (v : AbsoluteValue K ℝ) : 0 < scale x v :=
  prod_pos fun _ _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

private lemma log_scale (v : AbsoluteValue K ℝ) (hN : 1 ≤ N) :
    log (scale x v) = ((N:ℝ)-1) * ∑ i, log⁺ (v (x i)) := by
  unfold scale
  rw [Real.log_prod (by intros; positivity), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Real.log_pow, Nat.cast_sub hN, Nat.cast_one, posLog_eq_log_max_one (v.nonneg _)]

private lemma term_le (v : AbsoluteValue K ℝ) (σ : Equiv.Perm (Fin N)) :
    v (Equiv.Perm.sign σ • ∏ i, (vandermonde x) (σ i) i) ≤ scale x v := by
  have hsign (a : K) : v (Equiv.Perm.sign σ • a) = v a := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, v.map_prod, scale, ← Equiv.prod_comp σ (fun i => (max 1 (v (x i)))^(N-1))]
  apply prod_le_prod₀ (fun i _ => v.nonneg _)
  intro i _
  rw [vandermonde_apply, map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (by have := i.isLt; omega))

private lemma arch_bound (v : AbsoluteValue K ℝ) (hx : Injective x) (hN : 1 ≤ N) :
    log (v (vandermonde x).det) ≤ N * log N + ((N:ℝ)-1) * ∑ i, log⁺ (v (x i)) := by
  have hdet : v (vandermonde x).det ≤ (N:ℝ)^N * scale x v := by
    rw [Matrix.det_apply]
    refine (v.sum_le _ _).trans ?_
    apply (sum_le_card_nsmul _ _ _ (fun σ _ => term_le x v σ)).trans
    rw [nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (scale_pos x v).le
  have h := Real.log_le_log (v.pos (Matrix.det_vandermonde_ne_zero_iff.mpr hx)) hdet
  rw [Real.log_mul (by positivity) (scale_pos x v).ne', Real.log_pow, log_scale x v hN] at h
  exact h

private lemma finite_bound (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v)
    (hx : Injective x) (hN : 1 ≤ N) :
    log (v (vandermonde x).det) ≤ ((N:ℝ)-1) * ∑ i, log⁺ (v (x i)) := by
  rw [← log_scale x v hN]
  apply Real.log_le_log (v.pos (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  rw [Matrix.det_apply]
  exact (hna.apply_sum_le_sup univ_nonempty).trans
    (sup'_le _ _ fun σ _ => term_le x v σ)

section Global
variable [NumberField K]

private lemma product_formula {y : K} (hy : y ≠ 0) {T : Finset (FinitePlace K)}
    (hT : mulSupport (fun w : FinitePlace K => w y) ⊆ (T : Set (FinitePlace K))) :
    (∑ w : InfinitePlace K, (w.mult:ℝ) * log (w y)) + ∑ w ∈ T, log (w y) = 0 := by
  have h := congrArg Real.log (NumberField.prod_abs_eq_one hy)
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hT] at h
  have ha (w : InfinitePlace K) : w y ^ w.mult ≠ 0 := pow_ne_zero _ ((map_ne_zero w).2 hy)
  have hf (w : FinitePlace K) : w y ≠ 0 := (map_ne_zero w).2 hy
  rw [Real.log_mul (prod_ne_zero_iff.mpr (fun w _ => ha w))
      (prod_ne_zero_iff.mpr (fun w _ => hf w)), Real.log_prod (fun w _ => ha w),
      Real.log_prod (fun w _ => hf w), Real.log_one] at h
  simpa only [Real.log_pow] using h

private lemma height_bound {y : K} (hy : y ≠ 0) (T : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, (w.mult:ℝ)*log⁺ (w y)) + ∑ w ∈ T, log⁺ (w y) ≤
      Height.logHeight₁ y := by
  classical
  rw [NumberField.logHeight₁_eq]
  apply add_le_add le_rfl
  let S := (FinitePlace.hasFiniteMulSupport hy).toFinset
  have hsub : support (fun w : FinitePlace K => log⁺ (w y)) ⊆ ↑(T ∪ S) := by
    intro w hw
    apply mem_union.mpr
    right
    apply Set.Finite.mem_toFinset _ |>.mpr
    intro he
    change w y = 1 at he
    exact hw (by simp [he])
  rw [finsum_eq_finsetSum_of_support_subset _ hsub]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => posLog_nonneg)


private lemma total_bound (hx : Injective x) (hN : 1 ≤ N) (hnz : ∀ i, x i ≠ 0)
    (S : Finset (FinitePlace K)) :
    ∑ w ∈ S, (((N:ℝ)-1) * (∑ i, log⁺ (w (x i))) - log (w (vandermonde x).det)) ≤
      (Module.finrank ℚ K : ℝ) * (N * log N) + ((N:ℝ)-1) * ∑ i, Height.logHeight₁ (x i) := by
  classical
  let Δ := (vandermonde x).det
  have hd : Δ ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  let T := S ∪ (FinitePlace.hasFiniteMulSupport hd).toFinset
  have hsup : mulSupport (fun w : FinitePlace K => w Δ) ⊆ (T : Set (FinitePlace K)) := by
    intro w hw
    exact mem_union.mpr (.inr (Set.Finite.mem_toFinset _ |>.mpr hw))
  have hform := product_formula hd hsup
  have ha : (∑ w : InfinitePlace K, (w.mult:ℝ)*log (w Δ)) ≤
      (Module.finrank ℚ K : ℝ) * (N * log N) +
      ((N:ℝ)-1) * ∑ i, ∑ w : InfinitePlace K, (w.mult:ℝ)*log⁺ (w (x i)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul, sum_comm (s := univ)
      (t := (univ : Finset (InfinitePlace K))), mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have hw := mul_le_mul_of_nonneg_left (arch_bound x w.val hx hN)
      (Nat.cast_nonneg (α := ℝ) w.mult)
    rw [← mul_sum, mul_left_comm ((N:ℝ)-1)]
    simpa only [mul_add, InfinitePlace.coe_apply] using hw
  have hh := sum_le_sum (s := univ) (fun i _ => height_bound (hnz i) T)
  rw [sum_add_distrib, sum_comm (s := univ) (t := T)] at hh
  apply le_trans (b := ∑ w ∈ T, (((N:ℝ)-1) * (∑ i, log⁺ (w (x i))) - log (w Δ)))
  · refine sum_le_sum_of_subset_of_nonneg subset_union_left ?_
    intro w _ _
    exact sub_nonneg.mpr (finite_bound x w.val (FinitePlace.add_le w) hx hN)
  rw [sum_sub_distrib, ← mul_sum]
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hform, ha, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hN')]


end Global

private lemma pair_logs (v : AbsoluteValue K ℝ) (hx : Injective x) :
    (∑ i, ∑ j, log (v (x j - x i))) = 2 * log (v (vandermonde x).det) := by
  have hn (i : Fin N) (j : Fin N) (h : j ∈ Ioi i) : v (x j - x i) ≠ 0 :=
    (map_ne_zero v).2 (sub_ne_zero.mpr (hx.ne (mem_Ioi.mp h).ne'))
  have hu : log (v (vandermonde x).det) =
      ∑ i, ∑ j, if i < j then log (v (x j - x i)) else 0 := by
    rw [Matrix.det_vandermonde, v.map_prod, Real.log_prod]
    · apply sum_congr rfl
      intro i _
      rw [v.map_prod, Real.log_prod (hn i), ← sum_filter]
      congr 1
      ext j
      simp
    · intro i _
      rw [v.map_prod]
      exact prod_ne_zero_iff.mpr (hn i)
  rw [hu, two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j
    simp
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, ← neg_sub (x i), v.map_neg]

private lemma at_place (v : AbsoluteValue K ℝ) (hx : Injective x) :
    (∑ i, ∑ j, if i ≠ j then
      log⁺ (v (x i)) + log⁺ (v (x j)) - log (v (x j - x i)) else 0) =
       2 * (((N:ℝ)-1) * (∑ i, log⁺ (v (x i))) - log (v (vandermonde x).det)) := by
  have row (i : Fin N) :
      (∑ j, if i ≠ j then log⁺ (v (x i)) + log⁺ (v (x j)) - log (v (x j - x i)) else 0) =
      ((N:ℝ)-2)*log⁺ (v (x i)) + (∑ j, log⁺ (v (x j))) - ∑ j, log (v (x j - x i)) := by
    rw [← sum_filter, show (univ.filter fun j => i ≠ j) = univ.erase i by
      ext j; simp [ne_comm]]
    rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self,
      map_zero, Real.log_zero]
    ring
  simp_rw [row]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, pair_logs x v hx]
  ring

end Discrepancy

/-- Display (8) on the multiplicative group, in unnormalized number-field
units. The left counts both orders for any chosen finite set of finite
places. Divide both sides by the field degree to normalize the heights. -/
theorem eq8_multiplicative_proof {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 2 ≤ N)
    (x : Fin N → K) (hx : Function.Injective x) (hnz : ∀ i, x i ≠ 0)
    (S : Finset (FinitePlace K)) :
    (∑ w ∈ S, ∑ i, ∑ j, if i ≠ j then
      log⁺ (w (x i)) + log⁺ (w (x j)) - log (w (x j - x i)) else 0) ≤
    2 * ((Module.finrank ℚ K : ℝ) * (N * log N) +
      ((N:ℝ)-1) * ∑ i, Height.logHeight₁ (x i)) := by
  have hb := Discrepancy.total_bound x hx (by omega) hnz S
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun w _ => Discrepancy.at_place x w.val hx)

end RelEllLehmer
