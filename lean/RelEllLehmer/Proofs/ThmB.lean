-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelEllLehmer.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


public section
noncomputable section
open Real Finset
namespace RelEllLehmer

private theorem square_le_pow {p : ℝ} (hp : 5 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^2 ≤ p^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith
  | succ n hn ih =>
    have hreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ p]
    calc
      _ ≤ (2*(n:ℝ))^2 := by gcongr; linarith
      _ = (n:ℝ)^2 * 4 := by ring
      _ ≤ _ := mul_le_mul ih (by linarith) (by norm_num) (pow_nonneg (by linarith : 0 ≤ p) n)

/-- A fixed offset for the logarithmic block length. -/
private theorem offset {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ r : ℕ, 1 ≤ r ∧ C * (2 + B * (r + 4)) + δ ≤ δ * (r : ℝ)^2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt ((C*(2+5*B)+δ)/δ)
  have hR : 1 ≤ (r:ℝ) := le_trans (by
    apply (le_div_iff₀ hδ).mpr
    linarith [mul_nonneg hC.le hB]) hr.le
  refine ⟨r, by exact_mod_cast hR, ?_⟩
  have hh := (div_lt_iff₀ hδ).mp hr
  have h0 := mul_nonneg hC.le hB
  linarith only [mul_lt_mul_of_pos_left hh (show (0:ℝ) < r by linarith),
    mul_nonneg h0 (sub_nonneg.mpr hR), mul_nonneg hC.le (sub_nonneg.mpr hR),
    mul_nonneg hδ.le (sub_nonneg.mpr hR)]

/-- Choose a block for the deep case. Its growing contact dominates the
discrepancy term uniformly for all X ≥ 1. -/
theorem deep_parameter {p δ C B : ℝ} (hp : 5 ≤ p) (hδ : 0 < δ)
    (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ X : ℝ, 1 ≤ X → ∃ J : ℕ, 2 ≤ J ∧
      (J : ℝ) ≤ R * (1 + log X) ∧
      C * (X + B * J + 1) ≤ δ * (p^(J-1) - 1) := by
  obtain ⟨r, hr, hoff⟩ := offset hδ hC hB
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ log p :=
    (Real.le_log_iff_exp_le hp0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hl : 0 < log p := by linarith
  refine ⟨r + 4, by linarith [Nat.cast_nonneg (α := ℝ) r], ?_⟩
  intro X hX
  have hX0 : 0 < X := by linarith
  have hx := Real.log_nonneg hX
  let k := ⌈log X / log p⌉₊
  have hk : (k : ℝ) ≤ log X + 1 := by
    apply le_trans (Nat.ceil_lt_add_one (div_nonneg hx hl.le)).le
    exact add_le_add_left (div_le_self hx hp1) _
  have hpx : X ≤ p^k := by
    apply (Real.log_le_log_iff hX0 (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  refine ⟨r + k + 1, by omega, ?_, ?_⟩
  · push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hx]
  have hj : ((r+k+1 : ℕ) : ℝ) ≤ (r+4:ℝ)*X := by
    push_cast
    linarith [Real.log_le_sub_one_of_pos hX0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr hX)]
  rw [Nat.add_sub_cancel, pow_add]
  have hpower : (r : ℝ)^2 * X ≤ p^r * p^k :=
    mul_le_mul (square_le_pow hp hr) hpx hX0.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hpower hδ.le,
    mul_le_mul_of_nonneg_right hoff hX0.le,
    mul_le_mul_of_nonneg_left hj (mul_nonneg hC.le hB),
    mul_le_mul_of_nonneg_left hX hC.le,
    mul_le_mul_of_nonneg_left hX hδ.le]

/-- A single multiplier of the square root suffices in the shallow case.
Here K X + t is an upper bound for the logarithmic discrepancy. -/
theorem shallow_parameter {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ X : ℝ, 1 ≤ X → ∃ t : ℕ, 2 ≤ t ∧
      (t:ℝ) ≤ T * √X ∧ C * (K*X + t + 1) ≤ ((t:ℝ)^2 - 1) / 3 := by
  obtain ⟨r, hr, hoff⟩ := offset (δ := 1/3) (B := K+1) (by norm_num) hC (by linarith)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r+2, by linarith, ?_⟩
  intro X hX
  have hX0 : 0 < X := by linarith
  have hz : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt hX
  have hz' : √X ≤ X := by nlinarith [Real.sq_sqrt hX0.le]
  let t := ⌈(r:ℝ)*√X⌉₊ + 1
  have hlo : (r:ℝ)*√X + 1 ≤ t := by
    unfold t
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hhi : (t:ℝ) ≤ ((r:ℝ)+2)*√X := by
    unfold t
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ)*√X by positivity)]
  have hlarge : (2:ℝ) ≤ t := by linarith [one_le_mul_of_one_le_of_one_le hr' hz]
  refine ⟨t, by exact_mod_cast hlarge, hhi, ?_⟩
  have hsq : (r:ℝ)^2 * X ≤ (t:ℝ)^2 := by
    have ht : (r:ℝ)*√X ≤ t := by linarith
    simpa only [mul_pow, Real.sq_sqrt hX0.le] using pow_le_pow_left₀ (by positivity) ht 2
  have hcoef : K + ((r:ℝ)+2) ≤ 2 + (K+1)*(r+4) - 1 := by
    nlinarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) r)]
  have hmul : K*X + t + 1 ≤ (2 + (K+1)*(r+4))*X := by
    linarith only [hX, hhi, mul_le_mul_of_nonneg_right hcoef hX0.le,
      mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (r:ℝ)+2)]
  linarith only [hX, hsq, mul_le_mul_of_nonneg_right hoff hX0.le,
    mul_le_mul_of_nonneg_left hmul hC.le]

/-- Convert a logarithmic upper bound on the height multiplier to a lower
bound on height. -/
private theorem recover {d p h H r : ℝ} {a : ℕ} (hd : 0 < d) (hp : 0 < p)
    (hH : 0 < H) (hh : 1 ≤ H*h)
    (hlog : log H ≤ log d + 8 * a * log p + r) :
    1 / (d * p^(8*a)) * exp (-r) ≤ h := by
  have hcmp : H ≤ d * p^(8*a) * exp r := by
    apply (Real.log_le_log_iff hH (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hd.ne' (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    exact hlog
  rw [Real.exp_neg, ← one_div, div_mul_div_comm, one_mul]
  exact (one_div_le_one_div_of_le hH hcmp).trans ((div_le_iff₀' hH).mpr hh)

/-- The deep case of §7.1: in the exponent `8a + (7b+4)J`, two powers of `p^a` come from the
initial collision removal and six from the local origin; the extension of the translation
cocycle costs `4J`. -/
private theorem deep_bound {d p h X R C δ : ℝ} {a b J : ℕ}
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hC : 0 < C) (hX : X = log (3*d))
    (hJ : (J:ℝ) ≤ R*(1+log X))
    (hg : C*(X + ((b:ℝ)*log p)*J + 1) ≤ δ*(p^(J-1)-1))
    (hdeep : δ*(p^(J-1)-1) ≤ C*(log (2*d) + (b:ℝ)*J*log p +
      d * p^(b*J+2*(a+2*J+3*(a+b*J))) * h)) :
    1 / (d * p^(8*a)) * exp (-((7*b+4:ℝ)*R*log p*(1+log X))) ≤ h := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  have hle : log (2*d) ≤ X := hX.symm ▸ Real.log_le_log (by positivity) (by linarith)
  have hh : 1 ≤ d * p^(b*J+2*(a+2*J+3*(a+b*J))) * h := by
    have := le_of_mul_le_mul_left (hg.trans hdeep) hC
    linarith only [hle, this]
  apply recover hd0 hp0 (by positivity) hh
  rw [Real.log_mul hd0.ne' (by positivity), Real.log_pow]
  push_cast
  have hl : 0 ≤ log p := Real.log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (7*b+4:ℝ)*log p)]

private theorem x_bounds {d : ℝ} (hd : 1 ≤ d) :
    1 ≤ log (3*d) ∧ 1 + log (log (3*d)) ≤
      (1 / log 2 + 1) * log (log (9*d)) := by
  have hd0 : 0 < d := by linarith
  have hthree : 1 ≤ log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  have hX : 1 ≤ log (3*d) := hthree.trans (Real.log_le_log (by norm_num) (by linarith))
  have hY : log (9*d) = log 3 + log (3*d) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlog : log 2 ≤ log (log (9*d)) := Real.log_le_log (by norm_num) (by linarith)
  have hlog' : log (log (3*d)) ≤ log (log (9*d)) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨hX, by linarith [mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr h2).le,
    one_div_mul_cancel h2.ne']⟩

private theorem log_size {d p U t N : ℝ} {b n : ℕ}
    (hd : 0 < d) (hp : 0 < p) (hU : 0 < U) (ht : 0 < t) (hN : 0 < N)
    (hsize : N ≤ t * U * p^(b*n) * d) :
    log N ≤ t + U + (b:ℝ)*n*log p + log d := by
  have hm := Real.log_le_log hN hsize
  rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul ht.ne' hU.ne', Real.log_pow] at hm
  push_cast at hm
  linarith [Real.log_le_sub_one_of_pos ht, Real.log_le_sub_one_of_pos hU]

private theorem shallow_bound {d p h X U V S T C N : ℝ} {a b l n t k : ℕ}
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hC : 0 < C) (hU : 0 < U) (hV : 0 < V)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hX : X = log (3*d)) (h1 : 1 ≤ X)
    (hn : (n:ℝ) + 1 ≤ S*(1+log X)) (ht : 2 ≤ t) (ht' : (t:ℝ) ≤ T*√X)
    (hg : C*((1+U+(b:ℝ)*S*log p)*X+t+1) ≤ ((t:ℝ)^2 - 1)/3)
    (hN : 0 < N) (hsize : N ≤ t * U * p^(b*n) * d)
    (hk : (k:ℝ) ≤ V*(n+1)*l*t)
    (hsh : ((t:ℝ)^2 - 1)/3 ≤ C*(log (2*N)+N*p^(2*(a+n+k+l*t))*h)) :
    1 / (d * p^(8*a)) * exp (-((T+U+((b:ℝ)*S+2*(S+V*S*l*T+l*T))*log p) *
      (√X*(1+log X)))) ≤ h := by
  have hp0 : 0 < p := by linarith
  have hlog : 0 ≤ log p := Real.log_nonneg (by linarith)
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hln := log_size hd0 hp0 hU ht0 hN hsize
  have hx : 0 < X := by linarith
  have hnX : (n:ℝ) ≤ S*X := by
    linarith only [hn, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hS]
  have hNlog : log (2*N) ≤ (1+U+(b:ℝ)*S*log p)*X+t := by
    have hbase : log (2*d) ≤ X := by
      rw [hX]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hd0.ne'] at hbase
    rw [Real.log_mul (by norm_num) hN.ne']
    linarith only [hbase, hln, mul_le_mul_of_nonneg_left h1 hU.le,
      mul_le_mul_of_nonneg_left hnX (by positivity : 0 ≤ (b:ℝ)*log p)]
  have hh : 1 ≤ N*p^(2*(a+n+k+l*t))*h := by
    have := le_of_mul_le_mul_left (hg.trans hsh) hC
    linarith only [this, hNlog]
  apply recover hd0 hp0 (by positivity) hh
  rw [Real.log_mul hN.ne' (by positivity), Real.log_pow]
  push_cast
  let W := √X*(1+log X)
  have hz : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt h1
  have hy : 1 ≤ 1+log X := by linarith [Real.log_nonneg h1]
  have hzW : √X ≤ W := le_mul_of_one_le_right (sqrt_nonneg _) hy
  have hyW : 1+log X ≤ W := le_mul_of_one_le_left (by linarith : 0 ≤ 1+log X) hz
  have hnW : (n:ℝ) ≤ S*W := by
    linarith only [hn, mul_le_mul_of_nonneg_left hyW hS]
  have htW := ht'.trans (mul_le_mul_of_nonneg_left hzW hT)
  have hkW : (k:ℝ) ≤ V*S*l*T*W := by
    calc
      _ ≤ V*(n+1)*l*t := hk
      _ ≤ V*(S*(1+log X))*l*(T*√X) := by gcongr
      _ = _ := by unfold W; ring
  have hsum : (b:ℝ)*n + 2*(a+n+k+l*(t:ℝ)) ≤
      8*a + ((b:ℝ)*S+2*(S+V*S*l*T+l*T))*W := by
    linarith only [mul_le_mul_of_nonneg_left hnW (Nat.cast_nonneg (α := ℝ) b),
      hnW, hkW, mul_le_mul_of_nonneg_left htW (Nat.cast_nonneg (α := ℝ) l),
      Nat.cast_nonneg (α := ℝ) a]
  linarith only [hln, htW, mul_le_mul_of_nonneg_left (hz.trans hzW) hU.le,
    mul_le_mul_of_nonneg_right hsum hlog]

/-- The uniform analytic step of Theorem B. The two hypotheses on the
point are the contact/discrepancy inequalities with the sizes and height
costs of the ramified blocks and the Frobenius levels, respectively. -/
theorem one_place {p δ C U V : ℝ} (b s l : ℕ) (hp : 5 ≤ p)
    (hδ : 0 < δ) (hC : 0 < C) (hU : 0 < U) (hV : 0 < V) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d h : ℝ) (a n : ℕ), 1 ≤ d →
      (∀ J : ℕ, 2 ≤ J → J + max s J ≤ n →
        δ*(p^(J-1)-1) ≤ C*(log (2*d) + (b:ℝ)*J*log p +
          d * p^(b*J+2*(a+2*J+3*(a+b*J))) * h)) →
      (∀ t : ℕ, 2 ≤ t → ∃ (N : ℝ) (k : ℕ), 0 < N ∧ N ≤ t * U * p^(b*n) * d ∧
        (k:ℝ) ≤ V*(n+1)*l*t ∧
        ((t:ℝ)^2 - 1)/3 ≤ C*(log (2*N)+N*p^(2*(a+n+k+l*t))*h)) →
      1 / (d * p^(8*a)) * exp (-A * √(log (3*d)) * log (log (9*d))) ≤ h := by
  have hpl : 0 < log p := Real.log_pos (by linarith)
  obtain ⟨R, hR, hblock⟩ := deep_parameter (B := (b:ℝ)*log p) hp hδ hC (by positivity)
  have hR0 : 0 < R := by linarith
  let S := (s:ℝ)+2*R
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨T, hT, hlevel⟩ := shallow_parameter (K := 1+U+(b:ℝ)*S*log p) hC (by positivity)
  have hT0 : 0 < T := by linarith
  let F := (7*b+4:ℝ)*R*log p
  let G := T+U+((b:ℝ)*S+2*(S+V*S*l*T+l*T))*log p
  let M := 1 / log 2 + 1
  have htwo : 0 < log 2 := Real.log_pos (by norm_num)
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨(F+G)*M, by positivity, ?_⟩
  intro d h a n hd hdeep hsh
  let X := log (3*d)
  obtain ⟨hX, hY⟩ := x_bounds hd
  have hz : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt hX
  have hlog : 0 ≤ log X := Real.log_nonneg hX
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  have weaken : ∀ L : ℝ, L ≤ (F+G)*(√X*(1+log X)) →
      1 / (d*p^(8*a)) * exp (-L) ≤ h →
      1 / (d*p^(8*a)) * exp (-((F+G)*M) * √X * log (log (9*d))) ≤ h := by
    intro L hL hbound
    refine le_trans ?_ hbound
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hY' : 1+log X ≤ M*log (log (9*d)) := hY
    linarith only [hL, mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ (F+G)*√X)]
  obtain ⟨J, hj, hJR, hg⟩ := hblock X hX
  by_cases hcase : J + max s J ≤ n
  · refine weaken (F*(1+log X)) ?_
      (deep_bound hp hd hC rfl hJR hg (hdeep J hj hcase))
    calc
      _ ≤ (F+G)*(1*(1+log X)) := by rw [one_mul]; gcongr; linarith
      _ ≤ _ := by gcongr
  · have hn : (n:ℝ)+1 ≤ S*(1+log X) := by
      have hns : n+1 ≤ s+2*J := by omega
      have hns' : (n:ℝ)+1 ≤ s+2*(J:ℝ) := by exact_mod_cast hns
      unfold S
      linarith only [hns', hJR, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hlog]
    obtain ⟨t, ht, ht', hg'⟩ := hlevel X hX
    obtain ⟨N, k, hN, hsize, hk, hineq⟩ := hsh t ht
    refine weaken (G*(√X*(1+log X))) ?_
      (shallow_bound hp hd hC hU hV hS.le hT0.le rfl hX hn ht ht' hg' hN hsize hk hineq)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Use (7) and (8) at a single deep block length. -/
private theorem deep_contact {p D b s n J : ℕ} {δ C h : ℝ}
    (hp : 0 < p) (hD : 0 < D) (hC : 0 < C) (hd : DeepInput p b s δ C D n h)
    (hj : 2 ≤ J) (hn : J + max s J ≤ n) :
    δ*((p:ℝ)^(J-1)-1) ≤ C*(log (2*D) + (b:ℝ)*J*log p +
      D * (p:ℝ)^(b*J+2*(padicValNat p D+2*J+3*(padicValNat p D+b*J))) * max h 0) := by
  obtain ⟨N,E,hN,hsize,hlo,hhi⟩ := hd J hj hn
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcl : δ*((p:ℝ)^(J-1)-1) ≤ E/N := by
    apply (le_div_iff₀ hN0).mpr
    linarith only [hlo]
  have hlog : log (2*N) ≤ log (2*D)+(b:ℝ)*J*log p := by
    have hm : 2*(N:ℝ) ≤ (2*D)*(p:ℝ)^(b*J) := by linarith only [hsize]
    have hh := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by positivity : (2:ℝ)*D ≠ 0) (by positivity), Real.log_pow] at hh
    push_cast at hh
    exact hh
  refine (hcl.trans hhi).trans (mul_le_mul_of_nonneg_left (add_le_add hlog ?_) hC.le)
  rw [pow_add (p:ℝ) (b*J), ← mul_assoc (D:ℝ), mul_assoc ((D:ℝ)*_)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsize (by positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left h 0) (by positivity)) hN0.le

/-- Theorem B from the two contact estimates and global discrepancy.
The constants are chosen before the degree, height, and descent level. -/
theorem from_contacts {p b s l : ℕ} {δ C U V : ℝ} (hp : 5 ≤ p)
    (hδ : 0 < δ) (hC : 0 < C) (hU : 0 < U) (hV : 0 < V) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D n : ℕ) (h : ℝ), 0 < D →
      DeepInput p b s δ C D n h → ShallowInput p b l C U V D n h →
      thmBBound p 1 A D ≤ h := by
  obtain ⟨A, hA, hmain⟩ := one_place b s l (show (5:ℝ) ≤ p by exact_mod_cast hp) hδ hC hU hV
  refine ⟨A, hA, ?_⟩
  intro D n h hD hd hs
  have hp0 : 0 < p := by omega
  have haux : thmBBound p 1 A D ≤ max h 0 := by
    unfold thmBBound
    rw [← neg_mul, ← neg_mul]
    apply hmain D (max h 0) (padicValNat p D) n (by exact_mod_cast hD)
    · exact fun _ hj hn => deep_contact hp0 hD hC hd hj hn
    intro t ht
    obtain ⟨k,N,E,hk,hN,hsize,hlo,hhi⟩ := hs t ht
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨N, k, hN0, hsize, hk, (hlo.trans hhi).trans ?_⟩
    rw [mul_assoc (N:ℝ) _ (max h 0)]
    gcongr
    exact le_max_left _ _
  have hpos : 0 < thmBBound p 1 A D := by unfold thmBBound; positivity
  exact (le_max_iff.mp haux).resolve_right (not_le.mpr hpos)

-- The numerical implication uses weaker conditions than the geometric
-- application. Keep the latter's hypotheses in the public statement.
set_option linter.unusedVariables false in
theorem thmB_of_inputs_proof (p b s l : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hl : 1 ≤ l) (δ C C₁ C₂ : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ (D n : ℕ) (hgt : ℝ), 1 ≤ D → s ≤ n → 0 ≤ hgt →
        DeepInput p b s δ C D n hgt → ShallowInput p b l C C₁ C₂ D n hgt →
        thmBBound p c' C' D ≤ hgt := by
  obtain ⟨A, hA, hbnd⟩ := from_contacts (b := b) (s := s) (l := l) hp5 hδ hC hC₁ hC₂
  exact ⟨1, A, one_pos, hA, fun D n hgt hD _ _ => hbnd D n hgt hD⟩

end RelEllLehmer
