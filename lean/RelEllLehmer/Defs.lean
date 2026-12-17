-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
# Definitions: the bound of Theorem B and the inputs of its proof

* `thmBBound p c C D` is the right side of display (11), the bound of Theorem B.
* `DeepInput` records, for every admissible block length `J`, the conclusion (7) of §5.3 together
  with the global inequality (8) of §6 for the set `Z` of §5.3, its size bound `N ≤ D p^{bJ}`
  and its height bound `p^{2(a+2J+L)} h` with `L = 3(a + bJ)` and `a = v_p(D)`.
* `ShallowInput` records, for every `t ≥ 2`, the conclusion (10) of §6.2 together with (8) for the
  set `Z` of §6.1, its size bound `N ≤ t C₁ p^{bn} D`, its height bound (9) and the bound
  `k ≤ C₂ (n + 1) l t` of §6.1.

In both inputs `E` stands for the mean over the places above the fixed place `v` (local degree
weights) of the off-diagonal contact sum of the global point set.
-/

@[expose] public section
noncomputable section
namespace RelEllLehmer

/-- The right side of display (11) (Theorem B):
`c / (D · p^{8 v_p(D)}) · exp(-C · √(log 3D) · log log 9D)`. -/
def thmBBound (p : ℕ) (c C : ℝ) (D : ℕ) : ℝ :=
  c / ((D : ℝ) * (p : ℝ) ^ (8 * padicValNat p D)) *
    Real.exp (-(C * Real.sqrt (Real.log (3 * (D : ℝ))) * Real.log (Real.log (9 * (D : ℝ)))))

/-- The deep-case input of §7.1 (from §5.3 and (8)): for every block length `J ≥ 2` with
`n ≥ J + max(s, J)` there is a global set of `N` distinct points, `2 ≤ N ≤ D p^{bJ}`, of heights at
most `H₀ = p^{2(a + 2J + L)} h` (`L = 3(a + bJ)`, `a = v_p(D)`), whose mean off-diagonal contact `E`
satisfies (7) `δ N (p^{J-1} - 1) ≤ E` and (8) `E / N ≤ C (log 2N + N H₀)`. -/
def DeepInput (p b s : ℕ) (δ C : ℝ) (D n : ℕ) (hgt : ℝ) : Prop :=
  ∀ J : ℕ, 2 ≤ J → J + max s J ≤ n →
    ∃ (N : ℕ) (E : ℝ), 2 ≤ N ∧ (N : ℝ) ≤ (D : ℝ) * (p : ℝ) ^ (b * J) ∧
      δ * (N : ℝ) * ((p : ℝ) ^ (J - 1) - 1) ≤ E ∧
      E / (N : ℝ) ≤ C * (Real.log (2 * (N : ℝ)) + (N : ℝ) *
        ((p : ℝ) ^ (2 * (padicValNat p D + 2 * J + 3 * (padicValNat p D + b * J))) * hgt))

/-- The shallow-case input of §7.1 (from §6.1, §6.2 and (8)): for every `t ≥ 2` there are an
index `k ≤ C₂ (n + 1) l t` and a global set of `N` distinct points, `2 ≤ N ≤ t C₁ p^{bn} D`, of
heights at most (9) `p^{2(a + n + k + lt)} h` (`a = v_p(D)`), whose mean off-diagonal contact `E`
satisfies (10) `(t² - 1)/3 ≤ E / N` and (8) `E / N ≤ C (log 2N + N H₀)`. -/
def ShallowInput (p b l : ℕ) (C C₁ C₂ : ℝ) (D n : ℕ) (hgt : ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    ∃ (k N : ℕ) (E : ℝ), (k : ℝ) ≤ C₂ * ((n : ℝ) + 1) * (l : ℝ) * (t : ℝ) ∧ 2 ≤ N ∧
      (N : ℝ) ≤ (t : ℝ) * C₁ * (p : ℝ) ^ (b * n) * (D : ℝ) ∧
      ((t : ℝ) ^ 2 - 1) / 3 ≤ E / (N : ℝ) ∧
      E / (N : ℝ) ≤ C * (Real.log (2 * (N : ℝ)) + (N : ℝ) *
        ((p : ℝ) ^ (2 * (padicValNat p D + n + k + l * t)) * hgt))

end RelEllLehmer
