-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Depth estimates: Lemma 2.1 (1), display (3), display (6), §6.2

Proofs of the rows `eq1_second_inequality`, `eq3_multiplicative`, `eq3_iterate`,
`eq6_capped_contact` and `sec6_2_level_contact` of `RelEllLehmer.Paper.Statements`.
-/

public section
noncomputable section
namespace RelEllLehmer

/-! ## Lemma 2.1, second inequality of (1) -/

/-- **Lemma 2.1, second inequality of (1).** -/
theorem eq1_second_inequality_proof (u w : ℝ) (huw : u ≤ w) (f : ℝ → ℝ)
    (hpos : ∀ r ∈ Set.Icc u w, 0 < f r) (hanti : AntitoneOn f (Set.Icc u w)) :
    (w - u) / f u ≤ ∫ r in u..w, 1 / f r := by
  have hmono : MonotoneOn (fun r => 1 / f r) (Set.Icc u w) := by
    intro a ha b hb hab
    exact one_div_le_one_div_of_le (hpos b hb) (hanti ha hb hab)
  have hint : IntervalIntegrable (fun r => 1 / f r) MeasureTheory.volume u w := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le huw]
  have hconst : ∫ _ in u..w, 1 / f u = (w - u) / f u := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
  rw [← hconst]
  apply intervalIntegral.integral_mono_on huw intervalIntegrable_const hint
  intro r hr
  exact hmono ⟨le_rfl, huw⟩ hr hr.1

/-! ## Display (3), multiplicative group -/

/-- Binomial expansion of `(x + 1)^(n+2) - 1`, top term split off. -/
private lemma add_one_pow_sub_one {K : Type*} [CommRing K] (x : K) (n : ℕ) :
    (x + 1) ^ (n + 2) - 1 =
      x ^ (n + 2) + ∑ m ∈ Finset.range (n + 1), x ^ (m + 1) * ((n + 2).choose (m + 1) : K) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ' _ (n + 1)]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self]
  ring

/-- **Display (3), multiplicative group.** -/
theorem eq3_multiplicative_proof {K : Type*} [NormedField K] [IsUltrametricDist K] (p : ℕ)
    [Fact p.Prime] (u : K) (hu : ‖u - 1‖ < 1) :
    ‖u ^ p - 1‖ ≤ max (‖u - 1‖ ^ p) (‖(p : K)‖ * ‖u - 1‖) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hexp := add_one_pow_sub_one (u - 1) n
  rw [sub_add_cancel] at hexp
  rw [hexp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (by rw [norm_pow]) ?_)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro m hm
  rw [Finset.mem_range] at hm
  obtain ⟨k, hk⟩ : (n + 2) ∣ (n + 2).choose (m + 1) :=
    hp.dvd_choose_self (by omega) (by omega)
  rw [hk, norm_mul, norm_pow, Nat.cast_mul, norm_mul]
  have h1 : ‖(k : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K k
  have h2 : ‖u - 1‖ ^ (m + 1) ≤ ‖u - 1‖ := pow_le_of_le_one (norm_nonneg _) hu.le (by omega)
  have h3 : 0 ≤ ‖((n + 2 : ℕ) : K)‖ := norm_nonneg _
  calc ‖u - 1‖ ^ (m + 1) * (‖((n + 2 : ℕ) : K)‖ * ‖(k : K)‖)
      ≤ ‖u - 1‖ * (‖((n + 2 : ℕ) : K)‖ * 1) := by gcongr
    _ = ‖((n + 2 : ℕ) : K)‖ * ‖u - 1‖ := by ring

/-! ## Consequence of (3) -/

/-- **Consequence of (3).** -/
theorem eq3_iterate_proof (p : ℕ) (hp : 2 ≤ p) (c : ℕ → ℝ) (hc0 : 0 < c 0)
    (hstep : ∀ k, min ((p : ℝ) * c k) (1 + c k) ≤ c (k + 1)) (k : ℕ) :
    min ((p : ℝ) ^ k * c 0) 1 ≤ c k ∧ (1 ≤ c k → c k + 1 ≤ c (k + 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ (hstep k)
      have h0 : 0 ≤ min ((p : ℝ) ^ k * c 0) 1 :=
        le_min (mul_nonneg (pow_nonneg (by linarith) _) hc0.le) zero_le_one
      apply le_min
      · have hmul : min ((p : ℝ) ^ (k + 1) * c 0) 1 ≤ (p : ℝ) * min ((p : ℝ) ^ k * c 0) 1 := by
          rcases le_total ((p : ℝ) ^ k * c 0) 1 with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (le_of_eq (by ring))
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (by linarith)
        exact hmul.trans (mul_le_mul_of_nonneg_left ih (by linarith))
      · linarith [min_le_right ((p : ℝ) ^ (k + 1) * c 0) 1]
  · intro h1
    have hs := hstep k
    have h2 : 2 * c k ≤ (p : ℝ) * c k := mul_le_mul_of_nonneg_right hp' (by linarith)
    have h3 : min ((p : ℝ) * c k) (1 + c k) = 1 + c k := min_eq_right (by linarith)
    linarith

/-! ## Capped sums -/

/-- If nonnegative terms have sum at least one, the terms capped at one still have sum at least
one: either some term reaches one, or no term is capped. -/
private lemma one_le_sum_min_one {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hsum : 1 ≤ ∑ i ∈ S, a i) :
    1 ≤ ∑ i ∈ S, min 1 (a i) := by
  by_cases h : ∃ i ∈ S, 1 ≤ a i
  · obtain ⟨i, hi, h1⟩ := h
    calc (1 : ℝ) = min 1 (a i) := (min_eq_left h1).symm
      _ ≤ ∑ j ∈ S, min 1 (a j) :=
        Finset.single_le_sum (f := fun j => min 1 (a j))
          (fun j hj => le_min zero_le_one (ha j hj)) hi
  · push Not at h
    calc (1 : ℝ) ≤ ∑ i ∈ S, a i := hsum
      _ = ∑ i ∈ S, min 1 (a i) :=
        Finset.sum_congr rfl (fun i hi => (min_eq_right (h i hi).le).symm)

/-! ## §5.2, display (6) -/

/-- **§5.2, display (6) from (5).** -/
theorem eq6_capped_contact_proof {ι : Type*} (S : Finset ι) (p : ℕ) (hp : 2 ≤ p) (B₀ L : ℕ)
    (hL : 2 * B₀ ≤ L) (c₀ cL : ι → ℝ) (hc₀ : ∀ i ∈ S, 0 ≤ c₀ i)
    (hsum : ((p : ℝ) ^ (2 * B₀))⁻¹ ≤ ∑ i ∈ S, c₀ i)
    (hstep : ∀ i ∈ S, min ((p : ℝ) ^ L * c₀ i) 1 ≤ cL i) :
    1 ≤ ∑ i ∈ S, min 1 (cL i) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * B₀) := pow_pos (by linarith) _
  have hpL : (0 : ℝ) ≤ (p : ℝ) ^ L := pow_nonneg (by linarith) _
  have hscale : 1 ≤ ∑ i ∈ S, (p : ℝ) ^ L * c₀ i := by
    rw [← Finset.mul_sum]
    have h1 : (p : ℝ) ^ (2 * B₀) ≤ (p : ℝ) ^ L := pow_le_pow_right₀ hp1 hL
    calc (1 : ℝ) = (p : ℝ) ^ (2 * B₀) * ((p : ℝ) ^ (2 * B₀))⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (p : ℝ) ^ L * ∑ i ∈ S, c₀ i := mul_le_mul h1 hsum (inv_nonneg.2 hpos.le) hpL
  have key := one_le_sum_min_one S (fun i => (p : ℝ) ^ L * c₀ i)
    (fun i hi => mul_nonneg hpL (hc₀ i hi)) hscale
  refine key.trans (Finset.sum_le_sum fun i hi => ?_)
  exact le_min (min_le_left _ _) ((min_comm _ _).le.trans (hstep i hi))

/-! ## §6.2, contact between levels -/

/-- **§6.2, contact between levels.** Each step adds `min 1 c` to a depth `c ≥ 0`, and the capped
depths have sum at least one once the depths do. -/
theorem sec6_2_level_contact_proof {ι : Type*} (S : Finset ι) (p : ℕ) (hp : 2 ≤ p)
    (c : ℕ → ι → ℝ)
    (hc0 : ∀ y ∈ S, 0 ≤ c 0 y)
    (hstep : ∀ k, ∀ y ∈ S, min ((p : ℝ) * c k y) (c k y + 1) ≤ c (k + 1) y)
    (hsum : 1 ≤ ∑ y ∈ S, c 0 y) (k : ℕ) :
    1 + (k : ℝ) ≤ ∑ y ∈ S, c k y := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hnn : ∀ k, ∀ y ∈ S, 0 ≤ c k y := by
    intro k
    induction k with
    | zero => exact hc0
    | succ k ih =>
      intro y hy
      have h0 := ih y hy
      exact le_trans (le_min (mul_nonneg (by linarith) h0) (by linarith)) (hstep k y hy)
  have hgrow : ∀ k, ∀ y ∈ S, c k y + min 1 (c k y) ≤ c (k + 1) y := by
    intro k y hy
    have h0 := hnn k y hy
    refine le_trans ?_ (hstep k y hy)
    have h2 : 2 * c k y ≤ (p : ℝ) * c k y := mul_le_mul_of_nonneg_right hp' h0
    apply le_min
    · linarith [min_le_right 1 (c k y)]
    · linarith [min_le_left 1 (c k y)]
  induction k with
  | zero => simpa using hsum
  | succ k ih =>
    have h1 := one_le_sum_min_one S (c k) (hnn k) (by linarith)
    have h2 : ∑ y ∈ S, (c k y + min 1 (c k y)) ≤ ∑ y ∈ S, c (k + 1) y :=
      Finset.sum_le_sum (hgrow k)
    rw [Finset.sum_add_distrib] at h2
    push_cast
    linarith

end RelEllLehmer
