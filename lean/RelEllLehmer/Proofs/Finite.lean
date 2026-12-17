-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
noncomputable section
namespace RelEllLehmer

/-!
# Proofs of finite / combinatorial rows

`sec5_1_small_orbit`, `sec7_3_orbit_divides`, `sec6_1_constant_run`, `eq7_average`.
-/

/-! ## §5.1 a small orbit -/

/-- If every orbit size of a finite action is divisible by `m`, then `m` divides the size of
the set (the set is the disjoint union of its orbits). -/
private lemma dvd_card_of_dvd_card_orbit {G Z : Type*} [Group G] [MulAction G Z] [Finite Z]
    (m : ℕ) (hm : ∀ z : Z, m ∣ Nat.card (MulAction.orbit G z)) : m ∣ Nat.card Z := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient G Z) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G Z), Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => hm _

theorem sec5_1_small_orbit_proof {G Z : Type*} [Group G] [Finite G] [MulAction G Z] [Finite Z]
    [Nonempty Z] (p : ℕ) [Fact p.Prime] (hG : IsPGroup p G) (B₀ : ℕ)
    (hZ : padicValNat p (Nat.card Z) ≤ B₀) :
    ∃ z : Z, Nat.card (MulAction.orbit G z) ≤ p ^ B₀ := by
  by_contra hcon
  push Not at hcon
  have hp : p.Prime := Fact.out
  have hdvd : ∀ z : Z, p ^ (B₀ + 1) ∣ Nat.card (MulAction.orbit G z) := by
    intro z
    obtain ⟨n, hn⟩ := hG.card_orbit z
    have hlt := hcon z
    rw [hn] at hlt ⊢
    have hBn : B₀ < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    exact Nat.pow_dvd_pow p hBn
  have hcard : Nat.card Z ≠ 0 := Nat.card_pos.ne'
  have hall := dvd_card_of_dvd_card_orbit (G := G) _ hdvd
  rw [padicValNat_dvd_iff_le hcard] at hall
  omega

/-! ## §7.3 orbits of a normal subgroup -/

theorem sec7_3_orbit_divides_proof {G X : Type*} [Group G] [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (N : Subgroup G) [N.Normal] (x y : X) :
    Nat.card (MulAction.orbit N x) = Nat.card (MulAction.orbit N y) ∧
      Nat.card (MulAction.orbit N x) ∣ Nat.card X := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hg,
      ← MulAction.smul_orbit_eq_orbit_smul N x g, Set.ncard_smul_set]
  · rw [Nat.card_coe_set_eq]
    exact (MulAction.IsBlock.orbit_of_normal (G := G) (N := N) x).ncard_dvd_card
      ⟨x, MulAction.mem_orbit_self x⟩

/-! ## §6.1 choice of levels -/

private lemma antitone_of_step (sz : ℕ → ℕ)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k) : Antitone sz := by
  refine antitone_nat_of_succ_le fun k => ?_
  rcases hstep k with h | h <;> omega

/-- Between `a` and `a + j` the size is either unchanged or at least halved. -/
private lemma eq_or_halve (sz : ℕ → ℕ)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k) (a j : ℕ) :
    sz (a + j) = sz a ∨ 2 * sz (a + j) ≤ sz a := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    have hanti := antitone_of_step sz hstep
    have hle : sz (a + j) ≤ sz a := hanti (Nat.le_add_right a j)
    rw [← Nat.add_assoc]
    rcases hstep (a + j) with h | h
    · rw [h]; exact ih
    · right; omega

/-- A non-constant block of length `L` starting at `k` halves the size. -/
private lemma halve_of_not_const (sz : ℕ → ℕ)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k) (k L : ℕ)
    (hk : ¬ ∀ i ≤ L, sz (k + i) = sz k) : 2 * sz (k + L) ≤ sz k := by
  push Not at hk
  obtain ⟨i, hiL, hne⟩ := hk
  have hanti := antitone_of_step sz hstep
  have hle : sz (k + L) ≤ sz (k + i) := hanti (by omega)
  rcases eq_or_halve sz hstep k i with h | h
  · exact absurd h hne
  · omega

/-- If the first `j` blocks are all non-constant, the size has been halved `j` times. -/
private lemma pow_mul_le_of_blocks (sz : ℕ → ℕ)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k) (L : ℕ) (j : ℕ)
    (hblk : ∀ j' < j, ¬ ∀ i ≤ L, sz (j' * L + i) = sz (j' * L)) :
    2 ^ j * sz (j * L) ≤ sz 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih fun j' hj' => hblk j' (Nat.lt_succ_of_lt hj')
    have hh := halve_of_not_const sz hstep (j * L) L (hblk j (Nat.lt_succ_self j))
    have hidx : (j + 1) * L = j * L + L := by ring
    rw [hidx, pow_succ]
    calc 2 ^ j * 2 * sz (j * L + L) = 2 ^ j * (2 * sz (j * L + L)) := by ring
      _ ≤ 2 ^ j * sz (j * L) := Nat.mul_le_mul_left _ hh
      _ ≤ sz 0 := ih'

theorem sec6_1_constant_run_proof (sz : ℕ → ℕ) (d M L : ℕ) (hd : 1 ≤ d) (_hL : 1 ≤ L)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k)
    (hlow : ∀ k, d ≤ sz k) (h0 : sz 0 ≤ M * d) :
    ∃ k, k ≤ Nat.log 2 M * L ∧ ∀ i ≤ L, sz (k + i) = sz k := by
  -- `L ≥ 1` is not needed: for `L = 0` every `k` works.
  clear _hL
  by_contra hcon
  push Not at hcon
  set m := Nat.log 2 M with hm
  have hblk : ∀ j' < m + 1, ¬ ∀ i ≤ L, sz (j' * L + i) = sz (j' * L) := by
    intro j' hj' hall
    obtain ⟨i, hiL, hne⟩ := hcon (j' * L) (Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp hj'))
    exact hne (hall i hiL)
  have hpow := pow_mul_le_of_blocks sz hstep L (m + 1) hblk
  have hd' : 2 ^ (m + 1) * d ≤ M * d :=
    le_trans (Nat.mul_le_mul_left _ (hlow _)) (le_trans hpow h0)
  have hM : 2 ^ (m + 1) ≤ M := Nat.le_of_mul_le_mul_right hd' (by omega)
  have hlt : M < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  omega

/-! ## §5.3 display (7) -/

theorem eq7_average_proof {W Z : Type*} [Fintype Z] [DecidableEq Z] (places good : Finset W)
    (hgood : good ⊆ places) (wt : W → ℝ) (hwt : ∀ w ∈ places, 0 ≤ wt w) (δ : ℝ)
    (hδ : δ ≤ ∑ w ∈ good, wt w) (i : W → Z → Z → ℝ) (hi : ∀ w ∈ places, ∀ x y, 0 ≤ i w x y)
    (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ w ∈ good, ∀ x, R ≤ ∑ y, if x ≠ y then i w x y else 0) :
    δ * (Fintype.card Z : ℝ) * R ≤
      ∑ w ∈ places, wt w * ∑ x, ∑ y, if x ≠ y then i w x y else 0 := by
  have hS0 : ∀ w ∈ places, 0 ≤ ∑ x, ∑ y, if x ≠ y then i w x y else 0 := fun w hw =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact hi w hw x y
      · exact le_refl 0
  have hSgood : ∀ w ∈ good,
      (Fintype.card Z : ℝ) * R ≤ ∑ x, ∑ y, if x ≠ y then i w x y else 0 := by
    intro w hw
    have := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset Z)) => hrow w hw x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have hNR : 0 ≤ (Fintype.card Z : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR
  calc δ * (Fintype.card Z : ℝ) * R = δ * ((Fintype.card Z : ℝ) * R) := by ring
    _ ≤ (∑ w ∈ good, wt w) * ((Fintype.card Z : ℝ) * R) := mul_le_mul_of_nonneg_right hδ hNR
    _ = ∑ w ∈ good, wt w * ((Fintype.card Z : ℝ) * R) := Finset.sum_mul _ _ _
    _ ≤ ∑ w ∈ good, wt w * ∑ x, ∑ y, if x ≠ y then i w x y else 0 :=
        Finset.sum_le_sum fun w hw =>
          mul_le_mul_of_nonneg_left (hSgood w hw) (hwt w (hgood hw))
    _ ≤ ∑ w ∈ places, wt w * ∑ x, ∑ y, if x ≠ y then i w x y else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hgood fun w hw _ =>
          mul_nonneg (hwt w hw) (hS0 w hw)

end RelEllLehmer
