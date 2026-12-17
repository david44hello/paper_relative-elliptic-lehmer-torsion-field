-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import RelEllLehmer.Proofs.ThmA
public import RelEllLehmer.Proofs.ThmB

/-!
# Theorem A from the inputs of §7.1 at finitely many places

Theorem B (`thmB_of_inputs_proof`) at each prime of `S`, followed by §7.2 (`thmA_of_thmB_proof`).
-/

public section
noncomputable section
namespace RelEllLehmer

theorem thmA_of_inputs_proof {α : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hS5 : ∀ p ∈ S, 5 ≤ p)
    (ε : ℝ) (hε : 0 < ε) (hR : 16 / ε < (S.card : ℝ))
    (b s l : ℕ → ℕ) (hb : ∀ p ∈ S, 1 ≤ b p) (hs : ∀ p ∈ S, 1 ≤ s p) (hl : ∀ p ∈ S, 1 ≤ l p)
    (δ C C₁ C₂ : ℕ → ℝ) (hδ : ∀ p ∈ S, 0 < δ p) (hC : ∀ p ∈ S, 0 < C p)
    (hC₁ : ∀ p ∈ S, 0 < C₁ p) (hC₂ : ∀ p ∈ S, 0 < C₂ p)
    (deg : α → ℕ) (lev : ℕ → α → ℕ) (hgt : α → ℝ) (hdeg : ∀ x, 1 ≤ deg x)
    (hgt0 : ∀ x, 0 ≤ hgt x) (hlev : ∀ p ∈ S, ∀ x, s p ≤ lev p x)
    (hdeep : ∀ p ∈ S, ∀ x, DeepInput p (b p) (s p) (δ p) (C p) (deg x) (lev p x) (hgt x))
    (hshallow : ∀ p ∈ S, ∀ x,
      ShallowInput p (b p) (l p) (C p) (C₁ p) (C₂ p) (deg x) (lev p x) (hgt x)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ * (deg x : ℝ) ^ (-1 - ε) ≤ hgt x := by
  have hB : ∀ p ∈ S, ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ x, thmBBound p c' C' (deg x) ≤ hgt x := by
    intro p hpS
    obtain ⟨c', C', hc', hC', h⟩ := thmB_of_inputs_proof p (b p) (s p) (l p) (hS p hpS)
      (hS5 p hpS) (hb p hpS) (hs p hpS) (hl p hpS) (δ p) (C p) (C₁ p) (C₂ p) (hδ p hpS)
      (hC p hpS) (hC₁ p hpS) (hC₂ p hpS)
    exact ⟨c', C', hc', hC', fun x => h (deg x) (lev p x) (hgt x) (hdeg x) (hlev p hpS x)
      (hgt0 x) (hdeep p hpS x) (hshallow p hpS x)⟩
  choose! cf Cf hcf hCf hBf using hB
  exact thmA_of_thmB_proof S hS ε hε hR cf Cf hcf hCf deg hgt hdeg hBf

end RelEllLehmer
