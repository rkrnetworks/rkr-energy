import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-! # Suite A: Norms, Rational-Exponential Inequalities, Derivatives, and Discrete Invariance over `ℝ` -/


namespace MathBoundsSuite

noncomputable def fnA_norm (k0 a : ℝ) : ℝ :=
  Real.sqrt (k0 ^ 2 + a ^ 2)

noncomputable def fnA_scale (k0 x e0 : ℝ) : ℝ :=
  k0 * x / e0

noncomputable def fnA_compNorm (k0 x e0 : ℝ) : ℝ :=
  Real.sqrt (k0 ^ 2 + (fnA_scale k0 x e0) ^ 2)

noncomputable def fnA_quot (omega k : ℝ) : ℝ :=
  omega / k

noncomputable def fnA_invLinear (P h r : ℝ) : ℝ :=
  P / (2 * Real.pi * r * h)

noncomputable def fnA_invQuad (P r : ℝ) : ℝ :=
  P / (4 * Real.pi * r ^ 2)

noncomputable def fnA_expDecay (P h g r : ℝ) : ℝ :=
  fnA_invLinear P h r * Real.exp (-2 * g * r)

noncomputable def fnA_lorentz (r0 x : ℝ) : ℝ :=
  r0 / (r0 ^ 2 + x ^ 2)

noncomputable def fnA_scaledLorentz (k0 e0 r0 x : ℝ) : ℝ :=
  k0 * e0 * fnA_lorentz r0 x

def fnA_feedback (x_t : ℝ) (x_k d_k q_err_k : ℝ) : ℝ :=
  -(x_k - x_t) - d_k + q_err_k

def seqA_iter (X0 x_t : ℝ) (d err : ℕ → ℝ) : ℕ → ℝ
  | 0 => X0
  | k + 1 =>
    let xk := seqA_iter X0 x_t d err k
    xk + d k + fnA_feedback x_t xk (d k) (err k)

theorem suiteA_thm01_norm_gt_iff (k0 a : ℝ) (hk0 : 0 < k0) :
    k0 < fnA_norm k0 a ↔ a ≠ 0 := by
  unfold fnA_norm
  constructor
  · intro h h0
    subst h0
    have : Real.sqrt (k0 ^ 2 + 0 ^ 2) = k0 := by simp [Real.sqrt_sq hk0.le]
    linarith
  · intro hne
    have hpos : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    have h1 : k0 ^ 2 < k0 ^ 2 + a ^ 2 := by linarith
    calc k0 = Real.sqrt (k0 ^ 2) := (Real.sqrt_sq hk0.le).symm
      _ < Real.sqrt (k0 ^ 2 + a ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg k0) h1

theorem suiteA_thm02_quot_lt (omega c a : ℝ)
    (h_omega : 0 < omega) (hc : 0 < c) (hne : a ≠ 0) :
    fnA_quot omega (fnA_norm (omega / c) a) < c := by
  unfold fnA_quot
  have hk0 : 0 < omega / c := div_pos h_omega hc
  have hlt : omega / c < fnA_norm (omega / c) a :=
    (suiteA_thm01_norm_gt_iff (omega / c) a hk0).2 hne
  have hkx_pos : 0 < fnA_norm (omega / c) a := lt_trans hk0 hlt
  rw [div_lt_iff₀ hkx_pos]
  have := (div_lt_iff₀ hc).mp hlt
  linarith

theorem suiteA_thm03_scale_pos_iff (k0 x e0 : ℝ)
    (hk0 : 0 < k0) (heta : 0 < e0) :
    0 < fnA_scale k0 x e0 ↔ 0 < x := by
  unfold fnA_scale
  rw [div_pos_iff_of_pos_right heta, mul_pos_iff_of_pos_left hk0]

theorem suiteA_thm04_norm_exists_unique (k0 x e0 : ℝ)
    (hk0 : 0 < k0) (heta : 0 < e0) (hX : 0 < x) :
    ∃! kx : ℝ, k0 < kx ∧ kx ^ 2 = k0 ^ 2 + (fnA_scale k0 x e0) ^ 2 := by
  refine ⟨fnA_compNorm k0 x e0, ?_, ?_⟩
  · have halpha : 0 < fnA_scale k0 x e0 :=
      (suiteA_thm03_scale_pos_iff k0 x e0 hk0 heta).2 hX
    have hnn : 0 ≤ k0 ^ 2 + (fnA_scale k0 x e0) ^ 2 := by positivity
    refine ⟨?_, Real.sq_sqrt hnn⟩
    exact (suiteA_thm01_norm_gt_iff k0 (fnA_scale k0 x e0) hk0).2 halpha.ne'
  · rintro y ⟨hy_gt, hy_eq⟩
    have hy_pos : 0 ≤ y := le_of_lt (lt_trans hk0 hy_gt)
    unfold fnA_compNorm
    rw [← hy_eq, Real.sqrt_sq hy_pos]

theorem suiteA_thm05_compNorm_deriv_pos (k0 x e0 : ℝ)
    (hk0 : 0 < k0) (heta : 0 < e0) (hX : 0 < x) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun X => fnA_compNorm k0 X e0) d x := by
  have h_inner_pos : 0 < k0 ^ 2 + (k0 * x / e0) ^ 2 := by positivity
  have h1 : HasDerivAt (fun X => k0 * X / e0) (k0 / e0) x := by
    have ha : HasDerivAt (fun X => k0 * X) k0 x := by
      simpa using (hasDerivAt_id x).const_mul k0
    simpa [div_eq_mul_inv] using ha.div_const e0
  have h2 : HasDerivAt (fun X => (k0 * X / e0) ^ 2) (2 * (k0 * x / e0) * (k0 / e0)) x := by
    simpa [pow_one] using h1.pow 2
  have h3 : HasDerivAt (fun X => k0 ^ 2 + (k0 * X / e0) ^ 2) (2 * (k0 * x / e0) * (k0 / e0)) x := by
    simpa using h2.const_add (k0 ^ 2)
  have h4 : HasDerivAt (fun X => (k0 ^ 2 + (k0 * X / e0) ^ 2) ^ (1 / 2 : ℝ))
      (2 * (k0 * x / e0) * (k0 / e0) * (1 / 2 : ℝ) *
        (k0 ^ 2 + (k0 * x / e0) ^ 2) ^ ((1 / 2 : ℝ) - 1)) x :=
    h3.rpow_const (Or.inl h_inner_pos.ne')
  have heq : (fun X => (k0 ^ 2 + (k0 * X / e0) ^ 2) ^ (1 / 2 : ℝ)) =
      (fun X => fnA_compNorm k0 X e0) := by
    funext X; unfold fnA_compNorm fnA_scale; exact (Real.sqrt_eq_rpow _).symm
  rw [heq] at h4
  refine ⟨_, ?_, h4⟩
  have hpow_pos : 0 < (k0 ^ 2 + (k0 * x / e0) ^ 2) ^ ((1 / 2 : ℝ) - 1) :=
    Real.rpow_pos_of_pos h_inner_pos _
  positivity

theorem suiteA_thm06_ratio_mono (P h : ℝ) (hP : 0 < P) (hh : 0 < h) :
    (∀ r > 0, fnA_invLinear P h r / fnA_invQuad P r = 2 * r / h) ∧
    StrictMonoOn (fun r => fnA_invLinear P h r / fnA_invQuad P r) (Set.Ioi 0) ∧
    (∀ r K : ℝ, 0 < r → K * h / 2 < r → K < fnA_invLinear P h r / fnA_invQuad P r) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : ∀ r > 0, fnA_invLinear P h r / fnA_invQuad P r = 2 * r / h := by
    intro r hr
    unfold fnA_invLinear fnA_invQuad
    field_simp [hP.ne', hh.ne', hr.ne', hpi.ne']
    ring
  refine ⟨heq, ?_, fun r K hr hgt => ?_⟩
  · intro r1 hr1 r2 hr2 hlt
    dsimp only
    rw [heq r1 (Set.mem_Ioi.mp hr1), heq r2 (Set.mem_Ioi.mp hr2)]
    exact div_lt_div_of_pos_right (by linarith) hh
  · rw [heq r hr, lt_div_iff₀ hh]
    linarith

theorem suiteA_thm07_exp_crossover (P h g : ℝ)
    (hP : 0 < P) (hh : 0 < h) (hax : 0 < g) :
    (∀ r > 0, fnA_invQuad P r < fnA_expDecay P h g r ↔
      Real.exp (2 * g * r) < 2 * r / h) ∧
    (h < 1 / (Real.exp 1 * g) →
      ∃ r > 0, fnA_invQuad P r < fnA_expDecay P h g r) := by
  have hiff : ∀ r > 0, fnA_invQuad P r < fnA_expDecay P h g r ↔
      Real.exp (2 * g * r) < 2 * r / h := by
    intro r hr
    have hq_pos : 0 < fnA_invQuad P r := by
      unfold fnA_invQuad
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      positivity
    have hratio : fnA_invLinear P h r / fnA_invQuad P r = 2 * r / h :=
      (suiteA_thm06_ratio_mono P h hP hh).1 r hr
    have hexp_pos : 0 < Real.exp (2 * g * r) := Real.exp_pos _
    unfold fnA_expDecay
    rw [show (-2 * g * r : ℝ) = -(2 * g * r) by ring, Real.exp_neg]
    constructor
    · intro hlt
      have h1 : 1 < (fnA_invLinear P h r * (Real.exp (2 * g * r))⁻¹) / fnA_invQuad P r :=
        (one_lt_div hq_pos).2 hlt
      rw [mul_div_right_comm, hratio, mul_comm, inv_mul_eq_div, one_lt_div hexp_pos] at h1
      exact h1
    · intro hlt
      have h1 : 1 < (2 * r / h) / Real.exp (2 * g * r) := (one_lt_div hexp_pos).2 hlt
      rw [← hratio, ← inv_mul_eq_div, mul_comm, ← mul_div_right_comm, one_lt_div hq_pos] at h1
      exact h1
  refine ⟨hiff, fun hh_lt => ?_⟩
  refine ⟨1 / (2 * g), by positivity, ?_⟩
  rw [hiff (1 / (2 * g)) (by positivity)]
  have h1 : 2 * g * (1 / (2 * g)) = 1 := by field_simp [hax.ne']
  have h2 : 2 * (1 / (2 * g)) / h = 1 / (g * h) := by field_simp [hax.ne', hh.ne']; ring
  rw [h1, h2]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden_pos : 0 < Real.exp 1 * g := mul_pos he_pos hax
  have hprod : h * (Real.exp 1 * g) < 1 := (lt_div_iff₀ hden_pos).mp hh_lt
  rw [lt_div_iff₀ (mul_pos hax hh)]
  linarith

theorem suiteA_thm08_lorentz_deriv_neg (r0 x : ℝ) (hR : 0 < r0) (hX : 0 < x) :
    HasDerivAt (fnA_lorentz r0) (-2 * r0 * x / (r0 ^ 2 + x ^ 2) ^ 2) x ∧
    -2 * r0 * x / (r0 ^ 2 + x ^ 2) ^ 2 < 0 := by
  have hden_pos : 0 < r0 ^ 2 + x ^ 2 := by positivity
  have hden : HasDerivAt (fun X => r0 ^ 2 + X ^ 2) (2 * x) x := by
    have hp : HasDerivAt (fun X => X ^ 2) (2 * x) x := by
      simpa [pow_one] using (hasDerivAt_id x).pow 2
    simpa using hp.const_add (r0 ^ 2)
  have hinv : HasDerivAt (fun X => (r0 ^ 2 + X ^ 2)⁻¹) (-(2 * x) / (r0 ^ 2 + x ^ 2) ^ 2) x :=
    hden.inv hden_pos.ne'
  have hmul : HasDerivAt (fun X => r0 * (r0 ^ 2 + X ^ 2)⁻¹)
      (r0 * (-(2 * x) / (r0 ^ 2 + x ^ 2) ^ 2)) x :=
    hinv.const_mul r0
  have hderiv : HasDerivAt (fnA_lorentz r0) (-2 * r0 * x / (r0 ^ 2 + x ^ 2) ^ 2) x := by
    have heq : (fun X => r0 * (r0 ^ 2 + X ^ 2)⁻¹) = fnA_lorentz r0 := by
      funext X; unfold fnA_lorentz; rw [div_eq_mul_inv]
    rw [heq] at hmul
    convert hmul using 1
    ring
  refine ⟨hderiv, ?_⟩
  have hnum : -2 * r0 * x < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden_pos)

theorem suiteA_thm09_lorentz_strictAnti (k0 e0 r0 : ℝ)
    (hk0 : 0 < k0) (heta : 0 < e0) (hR : 0 < r0) :
    StrictAntiOn (fnA_scaledLorentz k0 e0 r0) (Set.Ioi 0) := by
  intro X1 hX1 X2 hX2 hlt
  unfold fnA_scaledLorentz fnA_lorentz
  have h1 : 0 < r0 ^ 2 + X1 ^ 2 := by positivity
  have h2 : 0 < r0 ^ 2 + X2 ^ 2 := by positivity
  have hsq : X1 ^ 2 < X2 ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hX1]) hlt
  have hden : r0 ^ 2 + X1 ^ 2 < r0 ^ 2 + X2 ^ 2 := by linarith
  have hdiv : r0 / (r0 ^ 2 + X2 ^ 2) < r0 / (r0 ^ 2 + X1 ^ 2) :=
    div_lt_div_of_pos_left hR h1 hden
  exact mul_lt_mul_of_pos_left hdiv (mul_pos hk0 heta)

theorem suiteA_thm10_discrete_invariant (r0 x_t X0 q : ℝ) (d err : ℕ → ℝ)
    (hX0 : r0 + q < X0)
    (hXt : r0 + q < x_t)
    (hq : ∀ k : ℕ, |err k| ≤ q) :
    (∀ k : ℕ, r0 < seqA_iter X0 x_t d err k) ∧
    (∀ k : ℕ, 1 ≤ k → |seqA_iter X0 x_t d err k - x_t| ≤ q) := by
  have h_step : ∀ m : ℕ, seqA_iter X0 x_t d err (m + 1) = x_t + err m := by
    intro m
    simp only [seqA_iter, fnA_feedback]
    ring
  have h_track : ∀ k : ℕ, 1 ≤ k → |seqA_iter X0 x_t d err k - x_t| ≤ q := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      rw [h_step m, show x_t + err m - x_t = err m by ring]
      exact hq m
  refine ⟨?_, h_track⟩
  intro k
  induction k with
  | zero =>
    simp only [seqA_iter]
    have hq0 : 0 ≤ q := le_trans (abs_nonneg (err 0)) (hq 0)
    linarith
  | succ m _ =>
    rw [h_step m]
    have hb := (abs_le.mp (hq m)).1
    linarith

end MathBoundsSuite
