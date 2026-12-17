-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


public section
noncomputable section
open Real Finset
namespace RelEllLehmer

/-- A finite list of distinct primes has at least one small primary part,
measured on the logarithmic scale. -/
theorem small_part {D : ℕ} (hD : 0 < D) {S : Finset ℕ} (hS : S.Nonempty)
    (hpr : ∀ p ∈ S, Nat.Prime p) :
    ∃ p ∈ S, (S.card : ℝ) * ((padicValNat p D : ℝ) * log p) ≤ log D := by
  have hprod : ∏ p ∈ S, p ^ padicValNat p D ≤ D := by
    calc
      _ = ∏ p ∈ S ∩ D.primeFactors, p ^ padicValNat p D := by
        symm
        apply Finset.prod_subset (inter_subset_left)
        intro p hp hp'
        have hn : ¬p ∣ D := fun hd => hp' (mem_inter.mpr ⟨hp,
          Nat.mem_primeFactors.mpr ⟨hpr p hp, hd, hD.ne'⟩⟩)
        rw [← Nat.factorization_def D (hpr p hp), Nat.factorization_eq_zero_of_not_dvd hn,
          pow_zero]
      _ = ∏ p ∈ S ∩ D.primeFactors, p ^ D.factorization p := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.factorization_def D (hpr p (mem_inter.mp hp).1)]
      _ ≤ ∏ p ∈ D.primeFactors, p ^ D.factorization p := by
        exact prod_le_prod_of_subset_of_one_le inter_subset_right
          (fun p hp _ => one_le_pow₀ (Nat.prime_of_mem_primeFactors hp).one_le)
      _ = D := (Nat.prod_primeFactors_pow_factorization hD.ne').symm
  have hc : ∏ p ∈ S, (p : ℝ) ^ padicValNat p D ≤ (D : ℝ) := by exact_mod_cast hprod
  have hp : ∀ p ∈ S, 0 < (p : ℝ) ^ padicValNat p D := by
    intro p h
    have : 0 < p := (hpr p h).pos
    positivity
  have hs := Real.log_le_log (prod_pos hp) hc
  rw [Real.log_prod (fun p h => (hp p h).ne')] at hs
  simp only [Real.log_pow] at hs
  obtain ⟨p, h, hm⟩ := S.exists_min_image
    (fun p => (padicValNat p D : ℝ) * log p) hS
  refine ⟨p, h, ?_⟩
  simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hm).trans hs

/-- Absorb the logarithmic loss into an arbitrary positive power, uniformly
right down to degree one. -/
theorem absorb {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ K : ℝ, ∀ d : ℝ, 1 ≤ d →
      C * √(log (3*d)) * log (log (9*d)) ≤ η * log d + K := by
  let a := η / (4 * C)
  have ha : 0 < a := by unfold a; positivity
  let b := 2 * C * (-1 - log a)
  refine ⟨η * log 9 + b^2 / (2*η), ?_⟩
  intro d hd
  have hd0 : 0 < d := by linarith
  have hx : 1 < log (9*d) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le (by linarith))
  have hx0 : 0 < log (9*d) := by linarith
  let z := √(log (9*d))
  have hz : 0 < z := Real.sqrt_pos.2 hx0
  have hsq : z^2 = log (9*d) := Real.sq_sqrt hx0.le
  have hlogs := Real.log_le_sub_one_of_pos (mul_pos ha hz)
  rw [Real.log_mul ha.ne' hz.ne', show log z = _ from Real.log_sqrt hx0.le] at hlogs
  have hscale : 2*C*a = η/2 := by unfold a; field_simp; ring
  have hlin : C*z*log (log (9*d)) ≤ η/2 * z^2 + b*z := by
    rw [← hscale]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hlogs (mul_pos hC hz).le]
  have hquad : b*z ≤ η/2*z^2 + b^2/(2*η) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*η)]
    nlinarith only [sq_nonneg (η*z - b)]
  have hs : √(log (3*d)) ≤ z :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
  calc
    _ ≤ C*z*log (log (9*d)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) (Real.log_pos hx).le
    _ ≤ η*z^2 + b^2/(2*η) := by linarith only [hlin, hquad]
    _ = _ := by rw [hsq, Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) hd0.ne']; ring

/-- A common leading constant works for all choices of place whose primary
part meets the indicated logarithmic budget. -/
theorem absorb_at_place {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (d p u V : ℝ) (a : ℕ),
      1 ≤ d → 0 < p → c ≤ u → V ≤ C → 8 * (a * log p) ≤ (ε/2)*log d →
      c' * d ^ (-1-ε) ≤ u / (d*p^(8*a)) * exp (-V * √(log (3*d)) * log (log (9*d))) := by
  obtain ⟨K, hK⟩ := absorb hC (half_pos hε)
  refine ⟨c * exp (-K), by positivity, ?_⟩
  intro d p u V a hd hp hu hV ha
  have hd0 : 0 < d := by linarith
  have hu0 := hc.trans_le hu
  have hx : 1 < log (9*d) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le (by linarith))
  have hVC : V * √(log (3*d)) * log (log (9*d)) ≤ C * √(log (3*d)) * log (log (9*d)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (sqrt_nonneg _)) (Real.log_pos hx).le
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_exp, Real.log_rpow hd0, Real.log_mul (by positivity) (by positivity),
      Real.log_div hu0.ne' (by positivity), Real.log_mul hd0.ne' (by positivity),
      Real.log_pow, Real.log_exp]
  push_cast
  linarith only [ha, hK d hd, hVC, Real.log_le_log hc hu]

/-- Choose the place after seeing the degree. The lower bound constant
remains independent of both the degree and the place selected. -/
theorem finite_places {S : Finset ℕ} (hS : S.Nonempty) (hpr : ∀ p ∈ S, Nat.Prime p)
    {c C : ℕ → ℝ} (hc : ∀ p ∈ S, 0 < c p) (hC : ∀ p ∈ S, 0 < C p)
    {ε : ℝ} (hε : 0 < ε) (hcount : 16 ≤ ε * S.card) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℕ, 0 < D → ∃ p ∈ S,
      κ * (D : ℝ) ^ (-1-ε) ≤ c p / (D * (p : ℝ)^(8*padicValNat p D)) *
        exp (-C p * √(log (3*D)) * log (log (9*D))) := by
  obtain ⟨q, hq, hmin⟩ := S.exists_min_image c hS
  obtain ⟨r, hr, hmax⟩ := S.exists_max_image C hS
  obtain ⟨κ, hκ, h⟩ := absorb_at_place (hc q hq) (hC r hr) hε
  refine ⟨κ, hκ, ?_⟩
  intro D hD
  obtain ⟨p, hp, hpart⟩ := small_part hD hS hpr
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hSp : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  refine ⟨p, hp, h D p (c p) (C p) (padicValNat p D) hd
    (by exact_mod_cast (hpr p hp).pos) (hmin p hp) (hmax p hp) ?_⟩
  apply le_of_mul_le_mul_left _ hSp
  linarith only [hpart, mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hd)]

theorem thmA_of_thmB_proof {α : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (ε : ℝ) (hε : 0 < ε)
    (hR : 16 / ε < (S.card : ℝ)) (c C : ℕ → ℝ) (hc : ∀ p ∈ S, 0 < c p) (hC : ∀ p ∈ S, 0 < C p)
    (deg : α → ℕ) (hgt : α → ℝ) (hdeg : ∀ x, 1 ≤ deg x)
    (hB : ∀ p ∈ S, ∀ x, thmBBound p (c p) (C p) (deg x) ≤ hgt x) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ * (deg x : ℝ) ^ (-1 - ε) ≤ hgt x := by
  have hSc : 0 < (S.card:ℝ) := lt_trans (by positivity) hR
  have hcount : 16 ≤ ε*S.card := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hR).le
  obtain ⟨κ, hκ, h⟩ := finite_places (Finset.card_pos.mp (by exact_mod_cast hSc)) hS hc hC hε hcount
  refine ⟨κ, hκ, ?_⟩
  intro x
  obtain ⟨p, hp, hpx⟩ := h (deg x) (hdeg x)
  apply le_trans _ (hB p hp x)
  simpa only [thmBBound, neg_mul] using hpx

end RelEllLehmer
