-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! The coordinate extension in Lemma 4.1. Write G for the group at level m,
N for level n = m + J, H for the subgroup acting trivially on both
coordinates, and X, Y for the additive coordinates from §3.1. The map ρ
reduces the level-n coordinates modulo the level-m modulus. -/

public section
noncomputable section
namespace RelEllLehmer

private theorem maps_powers {G A : Type*} [Group G] [AddCommGroup A]
    {u : G → A} (hu : ∀ g h, u (g*h) = u g + u h) (g : G) (k : ℕ) :
    u (g^k) = k • u g := by
  induction k with
  | zero =>
    have h := hu 1 1
    rw [one_mul] at h
    rw [pow_zero, zero_smul]
    exact (add_left_cancel (show u 1 + u 1 = u 1 + 0 by rw [add_zero, ← h]))
  | succ k ih => rw [pow_succ, hu, ih, succ_nsmul]

private theorem maps_difference {G A : Type*} [Group G] [AddCommGroup A]
    {u : G → A} (hu : ∀ g h, u (g*h) = u g + u h) (g h : G) :
    u (g*h⁻¹) = u g - u h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← hu, inv_mul_cancel_right]

/-- The power description of the kernel and the two coordinate systems
give a continuous extension after multiplication by the square of the
block modulus. The resulting function on G is a cocycle for its action. -/
theorem lemma4_1_extension_proof {G M A B : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
    [AddCommGroup A] [AddCommGroup B] (N H : Subgroup G) (p m J : ℕ)
    (X : G → B) (Y : N → A) (ρ : A →+ B)
    (hX : ∀ g h, X (g*h) = X g + X h) (hloc : IsLocallyConstant X)
    (hH : ∀ g ∈ H, X g = 0)
    (hY : ∀ g h, Y (g*h) = Y g + Y h) (hy : Function.Surjective Y)
    (hr : Function.Surjective ρ) (hker : ∀ z, ρ z = 0 → ∃ w, z = p^m • w)
    (hxy : ∀ g : N, X g = p^J • ρ (Y g))
    (hfix : ∀ (g : G) (x : M), p^m • x = 0 → g • x = x)
    (hfixN : ∀ (g : N) (x : M), p^(m+J) • x = 0 → (g : G) • x = x)
    (hpow : ∀ g : N, Y g = 0 → ∃ u v : N, (v : G) ∈ H ∧ g = u^(p^(m+J)) * v)
    (f : N → M) (hf : ∀ g h, f (g*h) = f g + (g : G) • f h)
    (hfH : ∀ g : N, (g : G) ∈ H → f g = 0) (hft : ∀ g, p^(m+J) • f g = 0) :
    ∃ F : G → M, Continuous F ∧ (∀ g h, F (g*h) = F g + g • F h) ∧
      (∀ g, p^m • F g = 0) ∧ (∀ g ∈ H, F g = 0) ∧
      ∀ g : N, F g = p^(2*J) • f g := by
  have hadd (g h : N) : f (g*h) = f g + f h := by
    rw [hf, hfixN g _ (hft h)]
  have desc (u v : N) (he : Y u = Y v) : f u = f v := by
    have hY0 : Y (u*v⁻¹) = 0 := by rw [maps_difference hY, he, sub_self]
    obtain ⟨a,b,hb,hab⟩ := hpow _ hY0
    apply sub_eq_zero.mp
    rw [← maps_difference hadd, hab, hadd, maps_powers hadd, hft, hfH b hb, add_zero]
  have well (u v : N) (he : ρ (Y u) = ρ (Y v)) : p^J • f u = p^J • f v := by
    obtain ⟨w,hw⟩ := hker (Y u - Y v) (by rw [map_sub, he, sub_self])
    obtain ⟨t,rfl⟩ := hy w
    have hd := desc (u*v⁻¹) (t^(p^m)) (by rw [maps_difference hY, hw, maps_powers hY])
    rw [maps_difference hadd, maps_powers hadd] at hd
    apply sub_eq_zero.mp
    rw [← smul_sub, hd, ← mul_smul, ← pow_add, Nat.add_comm J m, hft]
  obtain ⟨lift,hlift⟩ := (hr.comp hy).hasRightInverse
  have hl (z : B) : ρ (Y (lift z)) = z := hlift z
  let F := fun g : G => p^J • f (lift (X g))
  have tors (g : G) : p^m • F g = 0 := by
    unfold F
    rw [← mul_smul, ← pow_add, hft]
  have hcont : IsLocallyConstant F := hloc.comp (fun z => p^J • f (lift z))
  refine ⟨F, hcont.continuous, ?_, tors, ?_, ?_⟩
  · intro g h
    rw [hfix g _ (tors h)]
    unfold F
    rw [← smul_add, ← hadd]
    exact well _ _ (by rw [hl, hX, hY, map_add, hl, hl])
  · intro g hg
    have h1 : Y 1 = 0 := by simpa using maps_powers hY 1 0
    have hf1 : f 1 = 0 := by simpa using maps_powers hadd 1 0
    exact (well (lift (X g)) 1 (by rw [hl, hH g hg, h1, map_zero])).trans (by rw [hf1, smul_zero])
  · intro g
    have hw := well (lift (X g)) (g^(p^J)) (by rw [hl, hxy, maps_powers hY, map_nsmul])
    rw [maps_powers hadd, ← mul_smul, ← pow_add, ← two_mul] at hw
    exact hw

end RelEllLehmer
