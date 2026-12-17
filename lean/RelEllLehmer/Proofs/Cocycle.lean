-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Basic

public section
noncomputable section
namespace RelEllLehmer

/-- Compare the cocycle in the two orders. A Bézout identity eliminates
the factor prime to the order of the value. -/
theorem sec4_2_normalization_proof {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (f : G → M) (hf : ∀ g h, f (g * h) = f g + g • f h) (ζ : G) (hζ : ∀ g, ζ * g = g * ζ)
    (u : ℤ) (hu : ∀ m : M, ζ • m = u • m) (hfζ : f ζ = 0)
    (p n : ℕ) (hp : p.Prime) (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) (huw : u - 1 = (p : ℤ) ^ n * w)
    (hprim : ∀ g, ∃ K : ℕ, (p ^ K) • f g = 0) (g : G) :
    (p ^ n) • f g = 0 := by
  have hfix : u • f g = f g := by
    have eq := congrArg f (hζ g)
    rwa [hf, hf, hfζ, zero_add, smul_zero, add_zero, hu] at eq
  have hkill : w • ((p:ℤ)^n • f g) = 0 := by
    rw [← mul_smul, mul_comm w, ← huw, sub_smul, one_smul, hfix, sub_self]
  obtain ⟨K, hK⟩ := hprim g
  have hK' : (p:ℤ)^K • f g = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul, hK]
  have hcop : IsCoprime (p:ℤ) w := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hw)
  obtain ⟨a,b,hab⟩ := hcop.pow_left (m := K)
  have hpow : (p:ℤ)^K • ((p:ℤ)^n • f g) = 0 := by
    rw [smul_comm, hK', smul_zero]
  have heq := congrArg (fun z : ℤ => z • ((p:ℤ)^n • f g)) hab
  rw [add_smul, mul_smul, mul_smul, hpow, hkill, smul_zero, smul_zero, zero_add,
    one_smul, ← Nat.cast_pow, natCast_zsmul] at heq
  exact heq.symm

end RelEllLehmer
