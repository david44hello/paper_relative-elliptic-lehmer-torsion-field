-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The adjoint span calculation in §3.1. An explicit second difference
of upper shears isolates a matrix unit. Its conjugates span the trace kernel. -/

public section
noncomputable section
namespace RelEllLehmer

namespace Adjoint
variable {K : Type*} [Field K]
private abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

private def upper (t : K) : (Mat K)ˣ where
  val := !![1, t; 0, 1]
  inv := !![1, -t; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def swap : (Mat K)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def act (g : (Mat K)ˣ) (X : Mat K) : Mat K := g.val * X * g.inv

private def space (X : Mat K) : Submodule K (Mat K) :=
  Submodule.span K {Z | ∃ g : (Mat K)ˣ, Z = act g X - X}

private theorem generator (X : Mat K) (g : (Mat K)ˣ) : act g X - X ∈ space X :=
  Submodule.subset_span ⟨g, rfl⟩

private theorem conjugate (X : Mat K) (g : (Mat K)ˣ) {Y : Mat K} (hY : Y ∈ space X) :
    act g Y ∈ space X := by
  unfold space at hY
  induction hY using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨u, rfl⟩ := h
    have eq : act g (act u X - X) = (act (g*u) X - X) - (act g X - X) := by
      rw [sub_sub_sub_cancel_right]
      simp only [act, mul_sub, sub_mul, Units.val_mul, mul_assoc]
      rfl
    rw [eq]
    exact (space X).sub_mem (generator X _) (generator X _)
  | zero => simp [act]
  | add A B _ _ ha hb =>
    simpa only [act, mul_add, add_mul] using (space X).add_mem ha hb
  | smul t A _ ha =>
    simpa only [act, Matrix.mul_smul, Matrix.smul_mul] using (space X).smul_mem t ha

private theorem trace_zero (X : Mat K) {Y : Mat K} (hY : Y ∈ space X) :
    Matrix.trace Y = 0 := by
  unfold space at hY
  induction hY using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨g, rfl⟩ := h
    rw [Matrix.trace_sub, act, Matrix.trace_mul_cycle, g.inv_val, one_mul, sub_self]
  | zero => simp
  | add Y Z _ _ hY hZ => rw [Matrix.trace_add, hY, hZ, zero_add]
  | smul a Y _ hY => rw [Matrix.trace_smul, hY, smul_zero]

private theorem cancel_scalar (W : Submodule K (Mat K)) {Y : Mat K} {a : K}
    (ha : a ≠ 0) (h : a • Y ∈ W) : Y ∈ W := by
  simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ h

private def root : Mat K := !![0, 1; 0, 0]

private theorem shear (X : Mat K) (h2 : (2:K) ≠ 0) (Y : Mat K)
    (hY : Y - X ∈ space X) (hy : Y 1 0 ≠ 0) : root ∈ space X := by
  have hdiff (t : K) : act (upper t) Y - Y ∈ space X := by
    have eq : act (upper t) Y - Y =
        act (upper t) (Y-X) + (act (upper t) X-X) - (Y-X) := by
      simp only [act, mul_sub, sub_mul]
      abel
    rw [eq]
    exact (space X).sub_mem ((space X).add_mem (conjugate X _ hY) (generator X _)) hY
  have eq : (act (upper 1) Y - Y) + (act (upper (-1)) Y - Y) =
      (-(2:K)*Y 1 0) • root := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [act, upper, root, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ring
  exact cancel_scalar _ (mul_ne_zero (neg_ne_zero.mpr h2) hy)
    (eq ▸ (space X).add_mem (hdiff 1) (hdiff (-1)))

private theorem has_root (X : Mat K) (h2 : (2:K) ≠ 0)
    (hX : ∀ c : K, X ≠ Matrix.scalar (Fin 2) c) : root ∈ space X := by
  by_cases h10 : X 1 0 = 0
  · by_cases h01 : X 0 1 = 0
    · have hd : X 1 1 - X 0 0 ≠ 0 := by
        intro he
        apply hX (X 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.scalar_apply, h10, h01, sub_eq_zero.mp he]
      have eq : act (upper 1) X - X = (X 1 1 - X 0 0) • root := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [act, upper, root, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, h10, h01]
        ring
      exact cancel_scalar _ hd (eq ▸ generator X (upper 1))
    · refine shear X h2 (act swap X) (generator X swap) ?_
      simpa [act, swap, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using h01
  · exact shear X h2 X (by simp) h10

private theorem full (X Y : Mat K) (he : root ∈ space X)
    (hY : Matrix.trace Y = 0) : Y ∈ space X := by
  have hf := conjugate X swap he
  have hg := conjugate X (upper 1) hf
  have hh := (space X).add_mem ((space X).sub_mem hg hf) he
  have hd : Y 1 1 = -Y 0 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at hY
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hY)
  have eq : Y = (Y 0 0) • (act (upper 1) (act swap root) - act swap root + root) +
      (Y 0 1) • root + (Y 1 0) • act swap root := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [act, upper, swap, root, hd]
  exact eq.symm ▸ (space X).add_mem ((space X).add_mem ((space X).smul_mem (Y 0 0) hh)
    ((space X).smul_mem (Y 0 1) he)) ((space X).smul_mem (Y 1 0) hf)

end Adjoint

theorem sec3_1_traceless_span_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (hX : ∀ c : ZMod p, X ≠ Matrix.scalar (Fin 2) c)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Y ∈ Submodule.span (ZMod p)
        {Z | ∃ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
          Z = (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * X *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
              Matrix (Fin 2) (Fin 2) (ZMod p)) - X} ↔
      Matrix.trace Y = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  change Y ∈ Adjoint.space X ↔ Matrix.trace Y = 0
  exact ⟨fun h => Adjoint.trace_zero X h, Adjoint.full X Y (Adjoint.has_root X h2 hX)⟩

end RelEllLehmer
