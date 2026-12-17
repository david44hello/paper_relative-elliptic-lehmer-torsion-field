-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import RelEllLehmer.Proofs.Traceless
public import RelEllLehmer.Proofs.Sums
public import RelEllLehmer.Proofs.Finite
public import RelEllLehmer.Proofs.Depth
public import RelEllLehmer.Proofs.Cocycle
public import RelEllLehmer.Proofs.ThmA
public import RelEllLehmer.Proofs.ThmB
public import RelEllLehmer.Proofs.ThmAInputs
public import RelEllLehmer.Proofs.Extension
public import RelEllLehmer.Proofs.Vandermonde
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The paper's claims, one theorem per claim

Numbering follows the paper (sections §n.m, displays (n), Theorems A and B).

Theorems A and B are not formalized as stated: their inputs rest on the Néron–Tate height, upper
ramification groups, the formal group of an elliptic curve at a supersingular place, Serre's mod-`p`
surjectivity theorem, local class field theory and the discrepancy bound of Baker and Petsche.
What is proved here: the paper's own deductions of Theorem B from its intermediate results (7), (8),
(10) and the size bounds (§7.1), of Theorem A from Theorem B at finitely many places (§7.2), and the
elementary, combinatorial and algebraic steps of §§2–7 listed below. Each such deduction takes the
intermediate results as explicit hypotheses.
-/

public section
noncomputable section
namespace RelEllLehmer

/-! ## Theorems A and B (§1.2, §7.1, §7.2) -/

/-- **Theorem B, proof of (11) (§7.1).** For fixed data (a prime `p ≥ 5`, `b, s, l ≥ 1`, positive
`δ, C, C₁, C₂`) there are constants `c', C' > 0` such that every point with relative degree `D ≥ 1`,
minimal level `n ≥ s` and height `h ≥ 0` satisfying the deep-case input ((7), (8) of §5.3) and the
shallow-case input ((8), (9), (10) of §6) has `h ≥ c' / (D p^{8 v_p(D)}) · exp(-C' √(log 3D) log log 9D)`. -/
theorem thmB_of_inputs (p b s l : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hl : 1 ≤ l) (δ C C₁ C₂ : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ (D n : ℕ) (hgt : ℝ), 1 ≤ D → s ≤ n → 0 ≤ hgt →
        DeepInput p b s δ C D n hgt → ShallowInput p b l C C₁ C₂ D n hgt →
        thmBBound p c' C' D ≤ hgt :=
  thmB_of_inputs_proof p b s l hp hp5 hb hs hl δ C C₁ C₂ hδ hC hC₁ hC₂

/-- **Theorem A from Theorem B (§7.2).** Let `S` be a finite set of primes with `|S| > 16/ε`, and
suppose that a height function satisfies the bound of Theorem B at each `p ∈ S` with constants
`c_p, C_p > 0`. Then `h(x) ≥ c₀ D(x)^{-1-ε}` for one constant `c₀ > 0` and every point `x`. -/
theorem thmA_of_thmB {α : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (ε : ℝ) (hε : 0 < ε)
    (hR : 16 / ε < (S.card : ℝ)) (c C : ℕ → ℝ) (hc : ∀ p ∈ S, 0 < c p) (hC : ∀ p ∈ S, 0 < C p)
    (deg : α → ℕ) (hgt : α → ℝ) (hdeg : ∀ x, 1 ≤ deg x)
    (hB : ∀ p ∈ S, ∀ x, thmBBound p (c p) (C p) (deg x) ≤ hgt x) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ * (deg x : ℝ) ^ (-1 - ε) ≤ hgt x :=
  thmA_of_thmB_proof S hS ε hε hR c C hc hC deg hgt hdeg hB

/-- **Theorem A, non-CM case (§7.1 and §7.2 together).** Let `S` be a finite set of primes `p ≥ 5`
with `|S| > 16/ε`, each with fixed data as in `thmB_of_inputs`. If every point `x` satisfies, at each
`p ∈ S` with its minimal level `n_p(x) ≥ s_p`, the deep-case and shallow-case inputs of §7.1, then
`h(x) ≥ c₀ D(x)^{-1-ε}` for one constant `c₀ > 0`. -/
theorem thmA_of_inputs {α : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hS5 : ∀ p ∈ S, 5 ≤ p)
    (ε : ℝ) (hε : 0 < ε) (hR : 16 / ε < (S.card : ℝ))
    (b s l : ℕ → ℕ) (hb : ∀ p ∈ S, 1 ≤ b p) (hs : ∀ p ∈ S, 1 ≤ s p) (hl : ∀ p ∈ S, 1 ≤ l p)
    (δ C C₁ C₂ : ℕ → ℝ) (hδ : ∀ p ∈ S, 0 < δ p) (hC : ∀ p ∈ S, 0 < C p)
    (hC₁ : ∀ p ∈ S, 0 < C₁ p) (hC₂ : ∀ p ∈ S, 0 < C₂ p)
    (deg : α → ℕ) (lev : ℕ → α → ℕ) (hgt : α → ℝ) (hdeg : ∀ x, 1 ≤ deg x)
    (hgt0 : ∀ x, 0 ≤ hgt x) (hlev : ∀ p ∈ S, ∀ x, s p ≤ lev p x)
    (hdeep : ∀ p ∈ S, ∀ x, DeepInput p (b p) (s p) (δ p) (C p) (deg x) (lev p x) (hgt x))
    (hshallow : ∀ p ∈ S, ∀ x,
      ShallowInput p (b p) (l p) (C p) (C₁ p) (C₂ p) (deg x) (lev p x) (hgt x)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ * (deg x : ℝ) ^ (-1 - ε) ≤ hgt x :=
  thmA_of_inputs_proof S hS hS5 ε hε hR b s l hb hs hl δ C C₁ C₂ hδ hC hC₁ hC₂ deg lev hgt hdeg
    hgt0 hlev hdeep hshallow

/-! ## §1.1: no exponent below one -/

/-- **§1.1, sharpness.** If points `Q_m` (`m ≥ 1`, the `m`-division points of a point of height
`h₀ > 0`) have heights `h₀ / m^e` and degrees `1 ≤ D_m ≤ C m^e` (`e = 2` on `E`, `e = 1` on `𝔾_m`),
then no bound `h ≥ c D^{-κ}` with `c > 0` and exponent `κ < 1` holds for all of them. -/
theorem sec1_1_sharpness (e : ℕ) (he : 1 ≤ e) (h₀ C : ℝ) (hh₀ : 0 < h₀) (hC : 0 < C)
    (hgt : ℕ → ℝ) (deg : ℕ → ℕ) (hdeg1 : ∀ m, 1 ≤ m → 1 ≤ deg m)
    (hdeg : ∀ m, 1 ≤ m → (deg m : ℝ) ≤ C * (m : ℝ) ^ e)
    (hhgt : ∀ m, 1 ≤ m → hgt m = h₀ / (m : ℝ) ^ e) (κ c : ℝ) (hκ : κ < 1) (hc : 0 < c) :
    ∃ m, 1 ≤ m ∧ hgt m < c * (deg m : ℝ) ^ (-κ) :=
  sec1_1_sharpness_proof e he h₀ C hh₀ hC hgt deg hdeg1 hdeg hhgt κ c hκ hc

/-! ## §2: upper ramification -/

/-- **Lemma 2.1, second inequality of (1).** If the orbit size `r ↦ |I^r x|` is positive and
nonincreasing on `[u, w]`, then `∫_u^w dr / |I^r x| ≥ (w - u) / |I^u x|`. -/
theorem eq1_second_inequality (u w : ℝ) (huw : u ≤ w) (f : ℝ → ℝ)
    (hpos : ∀ r ∈ Set.Icc u w, 0 < f r) (hanti : AntitoneOn f (Set.Icc u w)) :
    (w - u) / f u ≤ ∫ r in u..w, 1 / f r :=
  eq1_second_inequality_proof u w huw f hpos hanti

/-! ## §3.1: generation of the traceless matrices -/

/-- **§3.1, traceless span.** For a prime `p ≥ 5` and a nonscalar `X ∈ M₂(𝔽_p)`, the span of the
matrices `g X g⁻¹ - X` (`g ∈ GL₂(𝔽_p)`) is exactly the space of traceless matrices. -/
theorem sec3_1_traceless_span (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (hX : ∀ c : ZMod p, X ≠ Matrix.scalar (Fin 2) c)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Y ∈ Submodule.span (ZMod p)
        {Z | ∃ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
          Z = (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * X *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
              Matrix (Fin 2) (Fin 2) (ZMod p)) - X} ↔
      Matrix.trace Y = 0 :=
  sec3_1_traceless_span_proof p hp X hX Y

/-! ## §4.2: normalization of the translation cocycle -/

/-- **§4.2, normalization.** Let `f` be a cocycle (`f(gh) = f(g) + g f(h)`) with values in a
`p`-primary module, `ζ` central acting by the scalar `u` with `u - 1 = p^n w`, `p ∤ w`, and
`f(ζ) = 0`. Comparing `f(ζg)` with `f(gζ)` gives `p^n f(g) = 0` for every `g`. -/
theorem sec4_2_normalization {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (f : G → M) (hf : ∀ g h, f (g * h) = f g + g • f h) (ζ : G) (hζ : ∀ g, ζ * g = g * ζ)
    (u : ℤ) (hu : ∀ m : M, ζ • m = u • m) (hfζ : f ζ = 0)
    (p n : ℕ) (hp : p.Prime) (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) (huw : u - 1 = (p : ℤ) ^ n * w)
    (hprim : ∀ g, ∃ K : ℕ, (p ^ K) • f g = 0) (g : G) :
    (p ^ n) • f g = 0 :=
  sec4_2_normalization_proof f hf ζ hζ u hu hfζ p n hp w hw huw hprim g

/-- **Lemma 4.1, extension of the cocycle (§4.2).** Here `G` is the group at level `m` (`G_m`), `N`
the group at level `n = m + J` (`G_n`) and `H` the subgroup fixing `𝓕`. The maps `X` and `Y` are the
additive coordinates of §3.1 at levels `m` and `n` (homomorphisms, `X` locally constant and zero on
`H`, `Y` onto), `ρ` reduces level-`n` coordinates modulo `p^m` (onto, with kernel `p^m`-multiples),
and the level-`m` coordinate of an element of `N` is `p^J` times its reduced level-`n` coordinate.
`G` fixes `M[p^m]` and `N` fixes `M[p^n]`; an element of `N` with zero level-`n` coordinate is a
`p^n`-th power times an element of `H`. Then a normalized cocycle `f` on `N` with values in
`M[p^n]`, zero on `H`, extends to a continuous cocycle `F` on `G` with values in `M[p^m]`, zero on
`H`, whose restriction to `N` is `p^{2J} f`. -/
theorem lemma4_1_extension {G M A B : Type*} [Group G] [TopologicalSpace G]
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
      ∀ g : N, F g = p^(2*J) • f g :=
  lemma4_1_extension_proof N H p m J X Y ρ hX hloc hH hY hy hr hker hxy hfix hfixN hpow f hf hfH hft

/-! ## §5: contact at a ramified place -/

/-- **Display (3), multiplicative group.** In a field with an ultrametric norm, if `‖u - 1‖ < 1` then
`‖u^p - 1‖ ≤ max(‖u - 1‖^p, ‖p‖ ‖u - 1‖)`; in valuations, `v(u^p - 1) ≥ min(p j, v(p) + j)` with
`j = v(u - 1) > 0`. -/
theorem eq3_multiplicative {K : Type*} [NormedField K] [IsUltrametricDist K] (p : ℕ)
    [Fact p.Prime] (u : K) (hu : ‖u - 1‖ < 1) :
    ‖u ^ p - 1‖ ≤ max (‖u - 1‖ ^ p) (‖(p : K)‖ * ‖u - 1‖) :=
  eq3_multiplicative_proof p u hu

/-- **Consequence of (3).** If depths satisfy `c_{k+1} ≥ min(p c_k, 1 + c_k)` with `c_0 > 0`, then
`k` steps give at least `min(p^k c_0, 1)`, and once depth one is attained each step adds at least one. -/
theorem eq3_iterate (p : ℕ) (hp : 2 ≤ p) (c : ℕ → ℝ) (hc0 : 0 < c 0)
    (hstep : ∀ k, min ((p : ℝ) * c k) (1 + c k) ≤ c (k + 1)) (k : ℕ) :
    min ((p : ℝ) ^ k * c 0) 1 ≤ c k ∧ (1 ≤ c k → c k + 1 ≤ c (k + 1)) :=
  eq3_iterate_proof p hp c hc0 hstep k

/-- **§5.1, a small orbit.** A finite `p`-group acting on a nonempty finite set `Z` with
`v_p(|Z|) ≤ B₀` has an orbit of size at most `p^{B₀}`. -/
theorem sec5_1_small_orbit {G Z : Type*} [Group G] [Finite G] [MulAction G Z] [Finite Z]
    [Nonempty Z] (p : ℕ) [Fact p.Prime] (hG : IsPGroup p G) (B₀ : ℕ)
    (hZ : padicValNat p (Nat.card Z) ≤ B₀) :
    ∃ z : Z, Nat.card (MulAction.orbit G z) ≤ p ^ B₀ :=
  sec5_1_small_orbit_proof p hG B₀ hZ

/-- **§5.2, display (6) from (5).** If nonnegative depths have sum at least `p^{-2B₀}` and after
`L ≥ 2B₀` multiplications each depth is at least `min(p^L c, 1)`, then the depths capped at one
have sum at least one. -/
theorem eq6_capped_contact {ι : Type*} (S : Finset ι) (p : ℕ) (hp : 2 ≤ p) (B₀ L : ℕ)
    (hL : 2 * B₀ ≤ L) (c₀ cL : ι → ℝ) (hc₀ : ∀ i ∈ S, 0 ≤ c₀ i)
    (hsum : ((p : ℝ) ^ (2 * B₀))⁻¹ ≤ ∑ i ∈ S, c₀ i)
    (hstep : ∀ i ∈ S, min ((p : ℝ) ^ L * c₀ i) 1 ≤ cL i) :
    1 ≤ ∑ i ∈ S, min 1 (cL i) :=
  eq6_capped_contact_proof S p hp B₀ L hL c₀ cL hc₀ hsum hstep

/-- **§5.3, display (7) from the row bounds.** If every row of the off-diagonal contact matrix has
sum at least `R ≥ 0` at each place of a set of total weight at least `δ`, and all contacts and
weights are nonnegative, then the weighted sum over places of the off-diagonal contact is at least
`δ N R` with `N = |Z|`. -/
theorem eq7_average {W Z : Type*} [Fintype Z] [DecidableEq Z] (places good : Finset W)
    (hgood : good ⊆ places) (wt : W → ℝ) (hwt : ∀ w ∈ places, 0 ≤ wt w) (δ : ℝ)
    (hδ : δ ≤ ∑ w ∈ good, wt w) (i : W → Z → Z → ℝ) (hi : ∀ w ∈ places, ∀ x y, 0 ≤ i w x y)
    (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ w ∈ good, ∀ x, R ≤ ∑ y, if x ≠ y then i w x y else 0) :
    δ * (Fintype.card Z : ℝ) * R ≤
      ∑ w ∈ places, wt w * ∑ x, ∑ y, if x ≠ y then i w x y else 0 :=
  eq7_average_proof places good hgood wt hwt δ hδ i hi R hR hrow

/-! ## §6: the unramified case -/

/-- **Display (8) on `𝔾_m` (§6).** For `N ≥ 2` distinct nonzero elements `x_i` of a number field `L`
and any finite set `S` of finite places of `L`, the sum over `w ∈ S` and ordered pairs `i ≠ j` of the
local projective contact `log⁺|x_i|_w + log⁺|x_j|_w - log|x_j - x_i|_w` is at most
`2([L:ℚ] N log N + (N - 1) Σ_i h_L(x_i))`, where `h_L` is the logarithmic height relative to `L`
(Mathlib's `Height.logHeight₁`, the sum over places with their multiplicities). The places carry
Mathlib's normalization, which includes the local degrees. The paper's form divides by `[L:ℚ]` and
takes `S` to be the places above `v`. -/
theorem eq8_multiplicative {L : Type*} [Field L] [NumberField L] {N : ℕ} (hN : 2 ≤ N)
    (x : Fin N → L) (hx : Function.Injective x) (hnz : ∀ i, x i ≠ 0)
    (S : Finset (NumberField.FinitePlace L)) :
    (∑ w ∈ S, ∑ i, ∑ j, if i ≠ j then
      Real.posLog (w (x i)) + Real.posLog (w (x j)) - Real.log (w (x j - x i)) else 0) ≤
    2 * ((Module.finrank ℚ L : ℝ) * (N * Real.log N) +
      ((N : ℝ) - 1) * ∑ i, Height.logHeight₁ (x i)) :=
  eq8_multiplicative_proof hN x hx hnz S

/-- **§6.1, choice of levels.** If sizes `s_k ≥ d ≥ 1` with `s_0 ≤ M d` either stay equal or at
least halve at each step, then for every `L ≥ 1` there is `k ≤ ⌊log₂ M⌋ · L` with the sizes constant
from `k` through `k + L`. -/
theorem sec6_1_constant_run (sz : ℕ → ℕ) (d M L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hstep : ∀ k, sz (k + 1) = sz k ∨ 2 * sz (k + 1) ≤ sz k)
    (hlow : ∀ k, d ≤ sz k) (h0 : sz 0 ≤ M * d) :
    ∃ k, k ≤ Nat.log 2 M * L ∧ ∀ i ≤ L, sz (k + i) = sz k :=
  sec6_1_constant_run_proof sz d M L hd hL hstep hlow h0

/-- **§6.2, contact between levels.** If nonnegative depths with sum at least one each grow at a
multiplication by `p` to at least `min(p c, c + 1)`, then after `k` multiplications their sum is at
least `1 + k`. -/
theorem sec6_2_level_contact {ι : Type*} (S : Finset ι) (p : ℕ) (hp : 2 ≤ p) (c : ℕ → ι → ℝ)
    (hc0 : ∀ y ∈ S, 0 ≤ c 0 y)
    (hstep : ∀ k, ∀ y ∈ S, min ((p : ℝ) * c k y) (c k y + 1) ≤ c (k + 1) y)
    (hsum : 1 ≤ ∑ y ∈ S, c 0 y) (k : ℕ) :
    1 + (k : ℝ) ≤ ∑ y ∈ S, c k y :=
  sec6_2_level_contact_proof S p hp c hc0 hstep hsum k

/-- **Display (10), the identity.** `(2/t) ∑_{0 ≤ i < j < t} (1 + i) = (t² - 1)/3`. -/
theorem eq10_identity (t : ℕ) (ht : 1 ≤ t) :
    (2 / (t : ℝ)) * ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, (1 + (i : ℝ)) =
      ((t : ℝ) ^ 2 - 1) / 3 :=
  eq10_identity_proof t ht

/-- **Display (10).** Let `Z` consist of `t` levels of `d` points each, with symmetric nonnegative
contacts, such that every point of level `i` has total contact at least `1 + i` with each level
`j > i`. Then `N⁻¹ ∑_{x ≠ y} i(x, y) ≥ (t² - 1)/3` with `N = t d`. -/
theorem eq10_average (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (c : Fin t × Fin d → Fin t × Fin d → ℝ) (hc0 : ∀ x y, 0 ≤ c x y)
    (hsymm : ∀ x y, c x y = c y x)
    (hlev : ∀ (x : Fin t × Fin d) (j : Fin t), x.1 < j → 1 + ((x.1 : ℕ) : ℝ) ≤ ∑ k : Fin d, c x (j, k)) :
    ((t : ℝ) ^ 2 - 1) / 3 ≤
      ((t : ℝ) * d)⁻¹ * ∑ x, ∑ y, if x ≠ y then c x y else 0 :=
  eq10_average_proof t d ht hd c hc0 hsymm hlev

/-! ## §7.3: implications -/

/-- **§7.3, divisibility of degrees.** For a group acting transitively on a finite set and a normal
subgroup `N`, all `N`-orbits have the same size, and that size divides the size of the set. -/
theorem sec7_3_orbit_divides {G X : Type*} [Group G] [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (N : Subgroup G) [N.Normal] (x y : X) :
    Nat.card (MulAction.orbit N x) = Nat.card (MulAction.orbit N y) ∧
      Nat.card (MulAction.orbit N x) ∣ Nat.card X :=
  sec7_3_orbit_divides_proof N x y

/-- **§7.3, division fields.** From Theorem A at `Q` (`h(Q) ≥ c [F(Q):F]^{-1-ε}`), `h(Q) = h(P)/m^e`
and the tower bound `[F(Q):F] ≤ [L(Q):L] [L:F]`:
`[L(Q):L] ≥ [L:F]⁻¹ (c m^e / h(P))^{1/(1+ε)}` (`e = 2` on `E`, `e = 1` on `𝔾_m`). -/
theorem sec7_3_division_fields (c ε hP hQ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hhP : 0 < hP)
    (e m dFQ dLQ dLF : ℕ) (hm : 1 ≤ m) (hdFQ : 1 ≤ dFQ) (hdLF : 1 ≤ dLF)
    (hA : c * (dFQ : ℝ) ^ (-1 - ε) ≤ hQ) (hdiv : hQ = hP / (m : ℝ) ^ e)
    (htower : dFQ ≤ dLQ * dLF) :
    (dLF : ℝ)⁻¹ * (c * (m : ℝ) ^ e / hP) ^ (1 / (1 + ε)) ≤ dLQ :=
  sec7_3_division_fields_proof c ε hP hQ hc hε hhP e m dFQ dLQ dLF hm hdFQ hdLF hA hdiv htower

/-- **§7.3, isogenies.** From Theorem A at a coordinate `R` of `ψ(P)` (`h_E(R) ≥ c D_R^{-1-ε}`),
the degree bound `D_R ≤ k D` and the height comparison `h_E(R) ≤ b h_A(P)`:
`h_A(P) ≥ c / (b k^{1+ε}) · D^{-1-ε}`. -/
theorem sec7_3_isogeny (c ε bc hE hA : ℝ) (hc : 0 < c) (hε : 0 < ε) (hbc : 0 < bc)
    (k D dR : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) (hdR1 : 1 ≤ dR) (hdR : dR ≤ k * D)
    (hThmA : c * (dR : ℝ) ^ (-1 - ε) ≤ hE) (hcomp : hE ≤ bc * hA) :
    c / (bc * (k : ℝ) ^ (1 + ε)) * (D : ℝ) ^ (-1 - ε) ≤ hA :=
  sec7_3_isogeny_proof c ε bc hE hA hc hε hbc k D dR hk hD hdR1 hdR hThmA hcomp

end RelEllLehmer
