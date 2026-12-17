-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean

public section
noncomputable section
namespace RelEllLehmer

/-! # Proofs: display (10), §1.1 sharpness, §7.3 division fields and isogenies -/

open Finset

/-! ## Display (10) -/

private lemma inner_sum (j : ℕ) :
    ∑ i ∈ Finset.range j, (1 + (i : ℝ)) = (j : ℝ) * (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma double_sum (t : ℕ) :
    ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) =
      ((t : ℝ) - 1) * t * (t + 1) / 6 := by
  induction t with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, inner_sum]; push_cast; ring

theorem eq10_identity_proof (t : ℕ) (ht : 1 ≤ t) :
    (2 / (t : ℝ)) * ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) =
      ((t : ℝ) ^ 2 - 1) / 3 := by
  rw [double_sum]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  field_simp
  ring

private lemma sum_range_ite_lt (t j : ℕ) (hj : j < t) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range t, (if i < j then f i else 0) = ∑ i ∈ Finset.range j, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma fin_double_sum (t : ℕ) :
    ∑ i : Fin t, ∑ j : Fin t, (if i < j then 1 + ((i : ℕ) : ℝ) else 0) =
      ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) := by
  rw [Finset.sum_comm]
  calc ∑ j : Fin t, ∑ i : Fin t, (if i < j then 1 + ((i : ℕ) : ℝ) else 0)
      = ∑ j : Fin t, ∑ i ∈ Finset.range t, (if i < (j : ℕ) then 1 + (i : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range]
        rfl
    _ = ∑ j : Fin t, ∑ i ∈ Finset.range (j : ℕ), (1 + (i : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sum_range_ite_lt t j j.isLt _
    _ = ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) :=
        (Finset.sum_range (fun j => ∑ i ∈ Finset.range j, (1 + (i : ℝ)))).symm

theorem eq10_average_proof (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (c : Fin t × Fin d → Fin t × Fin d → ℝ) (hc0 : ∀ x y, 0 ≤ c x y)
    (hsymm : ∀ x y, c x y = c y x)
    (hlev : ∀ (x : Fin t × Fin d) (j : Fin t), x.1 < j → 1 + ((x.1 : ℕ) : ℝ) ≤ ∑ k : Fin d, c x (j, k)) :
    ((t : ℝ) ^ 2 - 1) / 3 ≤
      ((t : ℝ) * d)⁻¹ * ∑ x, ∑ y, if x ≠ y then c x y else 0 := by
  set A := ∑ x : Fin t × Fin d, ∑ y : Fin t × Fin d, if x.1 < y.1 then c x y else 0 with hA_def
  set B := ∑ x : Fin t × Fin d, ∑ y : Fin t × Fin d, if y.1 < x.1 then c x y else 0 with hB_def
  set S := ∑ x : Fin t × Fin d, ∑ y : Fin t × Fin d, if x ≠ y then c x y else 0 with hS_def
  set T := ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) with hT_def
  -- Step 1: the off-diagonal sum dominates the sum over pairs on distinct levels.
  have hS : A + B ≤ S := by
    rw [hA_def, hB_def, hS_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h1 : x.1 < y.1
    · have hne : x ≠ y := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      have h2 : ¬ y.1 < x.1 := lt_asymm h1
      simp [h1, h2, hne]
    · by_cases h2 : y.1 < x.1
      · have hne : x ≠ y := fun h => by rw [h] at h2; exact lt_irrefl _ h2
        simp [h1, h2, hne]
      · simp only [h1, h2, ite_false, add_zero]
        split_ifs
        · exact hc0 x y
        · exact le_rfl
  -- Step 2: by symmetry the two level orders contribute equally.
  have hB : B = A := by
    rw [hB_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hsymm]
  -- Step 3: the level hypothesis bounds the upward sum.
  have hA : (d : ℝ) * T ≤ A := by
    calc (d : ℝ) * T
        = (d : ℝ) * ∑ i : Fin t, ∑ j : Fin t, (if i < j then 1 + ((i : ℕ) : ℝ) else 0) := by
          rw [fin_double_sum]
      _ = ∑ x : Fin t × Fin d, ∑ j : Fin t, (if x.1 < j then 1 + ((x.1 : ℕ) : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
          simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
      _ ≤ ∑ x : Fin t × Fin d, ∑ j : Fin t, (if x.1 < j then ∑ k : Fin d, c x (j, k) else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact hlev x j h
          · exact le_rfl
      _ = A := by
          rw [hA_def]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
  -- Step 4: combine with the identity of (10).
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hkey : 2 * ((d : ℝ) * T) ≤ S := by linarith
  calc ((t : ℝ) ^ 2 - 1) / 3 = ((t : ℝ) * d)⁻¹ * (2 * ((d : ℝ) * T)) := by
        rw [hT_def, double_sum]
        field_simp
        ring
    _ ≤ ((t : ℝ) * d)⁻¹ * S := by
        gcongr

/-! ## §1.1: no exponent below one -/

theorem sec1_1_sharpness_proof (e : ℕ) (he : 1 ≤ e) (h₀ C : ℝ) (_hh₀ : 0 < h₀) (hC : 0 < C)
    (hgt : ℕ → ℝ) (deg : ℕ → ℕ) (hdeg1 : ∀ m, 1 ≤ m → 1 ≤ deg m)
    (hdeg : ∀ m, 1 ≤ m → (deg m : ℝ) ≤ C * (m : ℝ) ^ e)
    (hhgt : ∀ m, 1 ≤ m → hgt m = h₀ / (m : ℝ) ^ e) (κ c : ℝ) (hκ : κ < 1) (hc : 0 < c) :
    ∃ m, 1 ≤ m ∧ hgt m < c * (deg m : ℝ) ^ (-κ) := by
  set a := max κ 0 with ha_def
  have ha1 : a < 1 := max_lt hκ one_pos
  have hκa : κ ≤ a := le_max_left _ _
  have hCa : 0 < C ^ a := Real.rpow_pos_of_pos hC a
  set K := h₀ * C ^ a / c with hK
  have hev : ∀ᶠ m : ℕ in Filter.atTop, K < (m : ℝ) ^ (1 - a) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop K
  obtain ⟨m, hmK, hm1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m, hm1, ?_⟩
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set M : ℝ := (m : ℝ) ^ e with hM
  have hMm : (m : ℝ) ≤ M := le_self_pow₀ hm1' (by omega)
  have hMpos : 0 < M := by linarith
  have hD1 : (1 : ℝ) ≤ deg m := by exact_mod_cast hdeg1 m hm1
  have hDpos : (0 : ℝ) < deg m := by linarith
  have hDM : (deg m : ℝ) ≤ C * M := hdeg m hm1
  have h1 : (deg m : ℝ) ^ (-a) ≤ (deg m : ℝ) ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have h2 : (C * M) ^ (-a) ≤ (deg m : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hDpos hDM (by linarith [le_max_right κ 0])
  have h3 : (C * M) ^ (-a) = C ^ (-a) * M ^ (-a) := Real.mul_rpow hC.le hMpos.le
  have h4 : (m : ℝ) ^ (1 - a) ≤ M ^ (1 - a) := Real.rpow_le_rpow (by linarith) hMm (by linarith)
  have h5 : M ^ (1 - a) = M * M ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hMpos, Real.rpow_one]
  have h6 : C ^ (-a) = (C ^ a)⁻¹ := Real.rpow_neg hC.le a
  have hKM : K < M * M ^ (-a) := h5 ▸ (hmK.trans_le h4)
  rw [hK, div_lt_iff₀ hc] at hKM
  have key : h₀ / M < c * (C ^ (-a) * M ^ (-a)) := by
    rw [h6, div_lt_iff₀ hMpos,
      show c * ((C ^ a)⁻¹ * M ^ (-a)) * M = (M * M ^ (-a) * c) / C ^ a by
        rw [div_eq_mul_inv]; ring,
      lt_div_iff₀ hCa]
    exact hKM
  rw [hhgt m hm1]
  calc h₀ / M < c * (C ^ (-a) * M ^ (-a)) := key
    _ = c * (C * M) ^ (-a) := by rw [h3]
    _ ≤ c * (deg m : ℝ) ^ (-a) := by gcongr
    _ ≤ c * (deg m : ℝ) ^ (-κ) := by gcongr

/-! ## §7.3: implications -/

theorem sec7_3_division_fields_proof (c ε hP hQ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hhP : 0 < hP)
    (e m dFQ dLQ dLF : ℕ) (hm : 1 ≤ m) (hdFQ : 1 ≤ dFQ) (hdLF : 1 ≤ dLF)
    (hA : c * (dFQ : ℝ) ^ (-1 - ε) ≤ hQ) (hdiv : hQ = hP / (m : ℝ) ^ e)
    (htower : dFQ ≤ dLQ * dLF) :
    (dLF : ℝ)⁻¹ * (c * (m : ℝ) ^ e / hP) ^ (1 / (1 + ε)) ≤ dLQ := by
  have hF : (0 : ℝ) < dFQ := by exact_mod_cast hdFQ
  have hL : (0 : ℝ) < dLF := by exact_mod_cast hdLF
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hme : (0 : ℝ) < (m : ℝ) ^ e := pow_pos hm' e
  have hFpow : 0 < (dFQ : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hF _
  have hpow : (dFQ : ℝ) ^ (-1 - ε) = ((dFQ : ℝ) ^ (1 + ε))⁻¹ := by
    rw [show (-1 - ε) = -(1 + ε) by ring, Real.rpow_neg hF.le]
  have h1 : c * (m : ℝ) ^ e / hP ≤ (dFQ : ℝ) ^ (1 + ε) := by
    rw [hdiv, hpow, ← div_eq_mul_inv, div_le_div_iff₀ hFpow hme] at hA
    rw [div_le_iff₀ hhP]
    linarith
  have h2 : (c * (m : ℝ) ^ e / hP) ^ (1 / (1 + ε)) ≤ (dFQ : ℝ) := by
    calc (c * (m : ℝ) ^ e / hP) ^ (1 / (1 + ε))
        ≤ ((dFQ : ℝ) ^ (1 + ε)) ^ (1 / (1 + ε)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = dFQ := by rw [one_div, Real.rpow_rpow_inv hF.le (by linarith)]
  have h3 : (dFQ : ℝ) ≤ (dLQ : ℝ) * dLF := by exact_mod_cast htower
  rw [inv_mul_le_iff₀ hL]
  calc (c * (m : ℝ) ^ e / hP) ^ (1 / (1 + ε)) ≤ (dFQ : ℝ) := h2
    _ ≤ (dLQ : ℝ) * dLF := h3
    _ = dLF * dLQ := mul_comm _ _

theorem sec7_3_isogeny_proof (c ε bc hE hA : ℝ) (hc : 0 < c) (hε : 0 < ε) (hbc : 0 < bc)
    (k D dR : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) (hdR1 : 1 ≤ dR) (hdR : dR ≤ k * D)
    (hThmA : c * (dR : ℝ) ^ (-1 - ε) ≤ hE) (hcomp : hE ≤ bc * hA) :
    c / (bc * (k : ℝ) ^ (1 + ε)) * (D : ℝ) ^ (-1 - ε) ≤ hA := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hR' : (0 : ℝ) < dR := by exact_mod_cast hdR1
  have hRkD : (dR : ℝ) ≤ (k : ℝ) * D := by exact_mod_cast hdR
  have h1 : ((k : ℝ) * D) ^ (-1 - ε) ≤ (dR : ℝ) ^ (-1 - ε) :=
    Real.rpow_le_rpow_of_nonpos hR' hRkD (by linarith)
  have h2 : ((k : ℝ) * D) ^ (-1 - ε) = (k : ℝ) ^ (-1 - ε) * (D : ℝ) ^ (-1 - ε) :=
    Real.mul_rpow hk'.le hD'.le
  have h3 : (k : ℝ) ^ (-1 - ε) = ((k : ℝ) ^ (1 + ε))⁻¹ := by
    rw [show (-1 - ε) = -(1 + ε) by ring, Real.rpow_neg hk'.le]
  have hkp : 0 < (k : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hk' _
  have hchain : c * ((k : ℝ) ^ (1 + ε))⁻¹ * (D : ℝ) ^ (-1 - ε) ≤ bc * hA := by
    calc c * ((k : ℝ) ^ (1 + ε))⁻¹ * (D : ℝ) ^ (-1 - ε)
        = c * ((k : ℝ) * D) ^ (-1 - ε) := by rw [h2, h3]; ring
      _ ≤ c * (dR : ℝ) ^ (-1 - ε) := by gcongr
      _ ≤ hE := hThmA
      _ ≤ bc * hA := hcomp
  have hlhs : c / (bc * (k : ℝ) ^ (1 + ε)) * (D : ℝ) ^ (-1 - ε) =
      (c * ((k : ℝ) ^ (1 + ε))⁻¹ * (D : ℝ) ^ (-1 - ε)) / bc := by
    field_simp
  rw [hlhs, div_le_iff₀ hbc]
  linarith [hchain]

end RelEllLehmer
