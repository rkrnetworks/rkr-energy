import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Suite B: Geometric Series, Cubic Monotonicity via IVT, and Piecewise Trigonometric Integrals over `ℝ` -/


namespace MathBoundsSuite

noncomputable def fnB_quadScale (K rho v : ℝ) : ℝ :=
  K * rho * v ^ 2 / 2

noncomputable def fnB_ratio (K_f K_r : ℝ) : ℝ :=
  K_r / K_f

noncomputable def fnB_powSeries (K_f K_r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fnB_powSeries K_f K_r n * fnB_ratio K_f K_r

noncomputable def fnB_cubic (a b c m : ℝ) : ℝ :=
  a * m ^ 3 - b * m ^ 2 + c * m

noncomputable def fnB_shiftedCubic (a b c R m : ℝ) : ℝ :=
  fnB_cubic a b c m + R * m

noncomputable def fnB_minShift (a b c : ℝ) : ℝ :=
  b ^ 2 / (3 * a) - c

noncomputable def fnB_piecewiseSin (A omega R_f R_r t : ℝ) : ℝ :=
  if 0 ≤ Real.sin (omega * t) then A * Real.sin (omega * t) / R_f
  else A * Real.sin (omega * t) / R_r

noncomputable def fnB_seriesMargin (w0 w1 R0 s0 K_f K_r : ℝ) (N : ℕ) : ℝ :=
  w0 * (1 + (R0 * fnB_powSeries K_f K_r N - s0) / (R0 * fnB_powSeries K_f K_r N)) - w1

theorem suiteB_thm01_quad_ratio (K_f K_r rho v : ℝ)
    (hKf : 0 < K_f) (hKr : K_f < K_r) (hrho : 0 < rho) (hv : v ≠ 0) :
    fnB_quadScale K_r rho v / fnB_quadScale K_f rho v = fnB_ratio K_f K_r ∧
    1 < fnB_ratio K_f K_r := by
  unfold fnB_quadScale fnB_ratio
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  refine ⟨?_, (one_lt_div hKf).2 hKr⟩
  field_simp [hKf.ne', hrho.ne', hv2]
  ring

theorem suiteB_thm02_powSeries_mono (K_f K_r : ℝ)
    (hKf : 0 < K_f) (hKr : K_f < K_r) :
    (∀ N : ℕ, fnB_powSeries K_f K_r N = (K_r / K_f) ^ N) ∧
    StrictMono (fnB_powSeries K_f K_r) := by
  have hform : ∀ N : ℕ, fnB_powSeries K_f K_r N = (K_r / K_f) ^ N := by
    intro N
    induction N with
    | zero => simp [fnB_powSeries]
    | succ k ih =>
      simp only [fnB_powSeries, fnB_ratio, ih, pow_succ]
  have hgt : 1 < K_r / K_f := (one_lt_div hKf).2 hKr
  refine ⟨hform, fun m n hmn => ?_⟩
  rw [hform m, hform n]
  exact pow_lt_pow_right₀ hgt hmn

theorem suiteB_thm03_pow_threshold_iff (K_f K_r D_target : ℝ) (N : ℕ)
    (hKf : 0 < K_f) (hKr : K_f < K_r) (hD : 1 < D_target) :
    D_target < fnB_powSeries K_f K_r N ↔
    Real.log D_target / Real.log (K_r / K_f) < (N : ℝ) := by
  have hform := (suiteB_thm02_powSeries_mono K_f K_r hKf hKr).1 N
  have hgt : 1 < K_r / K_f := (one_lt_div hKf).2 hKr
  have hlog_pos : 0 < Real.log (K_r / K_f) := Real.log_pos hgt
  have hD_pos : 0 < D_target := lt_trans zero_lt_one hD
  have hpow_pos : 0 < (K_r / K_f) ^ N := pow_pos (lt_trans zero_lt_one hgt) N
  rw [hform, ← Real.log_lt_log_iff hD_pos hpow_pos, Real.log_pow, div_lt_iff₀ hlog_pos]

theorem suiteB_thm04_cubic_deriv (a b c m : ℝ) :
    HasDerivAt (fnB_cubic a b c) (3 * a * m ^ 2 - 2 * b * m + c) m := by
  unfold fnB_cubic
  have h1 : HasDerivAt (fun x : ℝ => a * x ^ 3) (a * (3 * m ^ 2)) m := by
    simpa using ((hasDerivAt_id m).pow 3).const_mul a
  have h2 : HasDerivAt (fun x : ℝ => b * x ^ 2) (b * (2 * m)) m := by
    simpa [pow_one] using ((hasDerivAt_id m).pow 2).const_mul b
  have h3 : HasDerivAt (fun x : ℝ => c * x) c m := by
    simpa using (hasDerivAt_id m).const_mul c
  convert (h1.sub h2).add h3 using 1
  ring

theorem suiteB_thm05_cubic_neg_deriv_iff (a b c : ℝ) (ha : 0 < a) :
    (∃ m : ℝ, 3 * a * m ^ 2 - 2 * b * m + c < 0) ↔ 3 * a * c < b ^ 2 := by
  constructor
  · rintro ⟨m, hm⟩
    have hsq : 0 ≤ (3 * a * m - b) ^ 2 := sq_nonneg _
    have hid : 3 * a * (3 * a * m ^ 2 - 2 * b * m + c) = (3 * a * m - b) ^ 2 + (3 * a * c - b ^ 2) := by ring
    nlinarith
  · intro hdisc
    refine ⟨b / (3 * a), ?_⟩
    have hne : (3 * a : ℝ) ≠ 0 := by positivity
    have hval : 3 * a * (b / (3 * a)) ^ 2 - 2 * b * (b / (3 * a)) + c = (3 * a * c - b ^ 2) / (3 * a) := by
      field_simp [hne]; ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem suiteB_thm06_shifted_pos_deriv_iff (a b c R : ℝ) (ha : 0 < a) :
    (∀ m : ℝ, 0 < 3 * a * m ^ 2 - 2 * b * m + c + R) ↔
    fnB_minShift a b c < R := by
  unfold fnB_minShift
  have h3a : (0 : ℝ) < 3 * a := by positivity
  constructor
  · intro hall
    have hm := hall (b / (3 * a))
    have hval : 3 * a * (b / (3 * a)) ^ 2 - 2 * b * (b / (3 * a)) + c + R =
        R - (b ^ 2 / (3 * a) - c) := by
      field_simp [h3a.ne']; ring
    linarith
  · intro hR m
    have hsq : 0 ≤ (3 * a * m - b) ^ 2 := sq_nonneg _
    have hid : 3 * a * (3 * a * m ^ 2 - 2 * b * m + c + R) =
        (3 * a * m - b) ^ 2 + (3 * a * (R + c) - b ^ 2) := by ring
    have hpos : b ^ 2 < 3 * a * (R + c) := by
      have : b ^ 2 / (3 * a) < R + c := by linarith
      have hmul := (div_lt_iff₀ h3a).mp this
      linarith
    nlinarith

theorem suiteB_thm07_shifted_bijective (a b c R : ℝ)
    (ha : 0 < a) (hR : fnB_minShift a b c < R) :
    StrictMono (fnB_shiftedCubic a b c R) ∧
    (∀ y0 : ℝ, ∃! m : ℝ, fnB_shiftedCubic a b c R m = y0) := by
  have hderiv : ∀ m : ℝ, HasDerivAt (fnB_shiftedCubic a b c R) (3 * a * m ^ 2 - 2 * b * m + c + R) m := by
    intro m
    unfold fnB_shiftedCubic
    have h1 := suiteB_thm04_cubic_deriv a b c m
    have h2 : HasDerivAt (fun x : ℝ => R * x) R m := by simpa using (hasDerivAt_id m).const_mul R
    exact h1.add h2
  have hpos : ∀ m : ℝ, 0 < 3 * a * m ^ 2 - 2 * b * m + c + R :=
    (suiteB_thm06_shifted_pos_deriv_iff a b c R ha).2 hR
  have hmono : StrictMono (fnB_shiftedCubic a b c R) :=
    strictMono_of_deriv_pos fun m => by rw [(hderiv m).deriv]; exact hpos m
  have hcont : Continuous (fnB_shiftedCubic a b c R) :=
    continuous_iff_continuousAt.mpr fun m => (hderiv m).continuousAt
  refine ⟨hmono, fun y0 => ?_⟩
  set d_min : ℝ := (R - fnB_minShift a b c) / 2
  have hd_pos : 0 < d_min := by simp only [d_min]; linarith
  have hslope_lb : ∀ m : ℝ, d_min ≤ deriv (fnB_shiftedCubic a b c R) m := by
    intro m
    rw [(hderiv m).deriv]
    have hsq : 0 ≤ (3 * a * m - b) ^ 2 := sq_nonneg _
    have h3a : (0 : ℝ) < 3 * a := by positivity
    have hid : 3 * a * (3 * a * m ^ 2 - 2 * b * m + c + R) =
        (3 * a * m - b) ^ 2 + 3 * a * (R - fnB_minShift a b c) := by
      unfold fnB_minShift; field_simp [h3a.ne']; ring
    have hge : R - fnB_minShift a b c ≤ 3 * a * m ^ 2 - 2 * b * m + c + R := by nlinarith
    simp only [d_min]; linarith
  have h0 : fnB_shiftedCubic a b c R 0 = 0 := by unfold fnB_shiftedCubic fnB_cubic; ring
  have h_lb : ∀ x ≥ 0, d_min * x ≤ fnB_shiftedCubic a b c R x := by
    intro x hx
    have hdiff : ∀ t ∈ Set.Icc 0 x, 0 ≤ deriv (fun u => fnB_shiftedCubic a b c R u - d_min * u) t := by
      intro t _
      have hd2 : HasDerivAt (fun u => fnB_shiftedCubic a b c R u - d_min * u)
          (deriv (fnB_shiftedCubic a b c R) t - d_min) t := by
        have ht1 := hderiv t
        have ht2 : HasDerivAt (fun u : ℝ => d_min * u) d_min t := by
          simpa using (hasDerivAt_id t).const_mul d_min
        rw [ht1.deriv]
        exact ht1.sub ht2
      rw [hd2.deriv]
      linarith [hslope_lb t]
    have hmono2 : MonotoneOn (fun u => fnB_shiftedCubic a b c R u - d_min * u) (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (hcont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ => ((hderiv t).sub (by simpa using (hasDerivAt_id t).const_mul d_min)).differentiableAt.differentiableWithinAt)
        (fun t ht => hdiff t (interior_subset ht))
    have := hmono2 (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx) hx
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  have h_ub : ∀ x ≤ 0, fnB_shiftedCubic a b c R x ≤ d_min * x := by
    intro x hx
    have hdiff : ∀ t ∈ Set.Icc x 0, 0 ≤ deriv (fun u => fnB_shiftedCubic a b c R u - d_min * u) t := by
      intro t _
      have hd2 : HasDerivAt (fun u => fnB_shiftedCubic a b c R u - d_min * u)
          (deriv (fnB_shiftedCubic a b c R) t - d_min) t := by
        have ht1 := hderiv t
        have ht2 : HasDerivAt (fun u : ℝ => d_min * u) d_min t := by
          simpa using (hasDerivAt_id t).const_mul d_min
        rw [ht1.deriv]
        exact ht1.sub ht2
      rw [hd2.deriv]
      linarith [hslope_lb t]
    have hmono2 : MonotoneOn (fun u => fnB_shiftedCubic a b c R u - d_min * u) (Set.Icc x 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (hcont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ => ((hderiv t).sub (by simpa using (hasDerivAt_id t).const_mul d_min)).differentiableAt.differentiableWithinAt)
        (fun t ht => hdiff t (interior_subset ht))
    have := hmono2 (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx) hx
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  set B : ℝ := |y0| / d_min + 1
  have hB : 0 ≤ B := by positivity
  have hlo : fnB_shiftedCubic a b c R (-B) ≤ y0 := by
    have h1 := h_ub (-B) (by linarith)
    have h2 : d_min * (-B) = -(|y0| + d_min) := by
      simp only [B]; field_simp [hd_pos.ne']
    have h3 : -|y0| ≤ y0 := neg_abs_le y0
    linarith
  have hhi : y0 ≤ fnB_shiftedCubic a b c R B := by
    have h1 := h_lb B hB
    have h2 : d_min * B = |y0| + d_min := by
      simp only [B]; field_simp [hd_pos.ne']
    have h3 : y0 ≤ |y0| := le_abs_self y0
    linarith
  have hivt := intermediate_value_Icc (by linarith : -B ≤ B) hcont.continuousOn ⟨hlo, hhi⟩
  rcases hivt with ⟨m, _, hm⟩
  exact ⟨m, hm, fun m' hm' => hmono.injective (hm'.trans hm.symm)⟩

theorem suiteB_thm08_piecewise_sin_integral (A omega R_f R_r : ℝ)
    (hA : 0 < A) (hw : 0 < omega) (hRf : 0 < R_f) (hRr : R_f < R_r) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / omega), fnB_piecewiseSin A omega R_f R_r t) =
      A * (1 / R_f - 1 / R_r) * (2 / omega) ∧
    0 < A * (1 / R_f - 1 / R_r) * (2 / omega) := by
  have h_sin_int : ∀ a b : ℝ,
      (∫ t in a..b, Real.sin (omega * t)) = (Real.cos (omega * a) - Real.cos (omega * b)) / omega := by
    intro a b
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => -Real.cos (omega * t) / omega) (Real.sin (omega * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => omega * t) omega x := by
        simpa using (hasDerivAt_id x).const_mul omega
      have h2 : HasDerivAt (fun t => Real.cos (omega * t)) (-Real.sin (omega * x) * omega) x :=
        (Real.hasDerivAt_cos (omega * x)).comp x h1
      have h3 : HasDerivAt (fun t => -Real.cos (omega * t) / omega)
          (-(-Real.sin (omega * x) * omega) / omega) x :=
        (h2.neg).div_const omega
      convert h3 using 1
      field_simp [hw.ne']
    have hint : IntervalIntegrable (fun t => Real.sin (omega * t)) MeasureTheory.volume a b :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hpi_w : 0 ≤ Real.pi / omega := div_nonneg Real.pi_pos.le hw.le
  have h2pi_w : Real.pi / omega ≤ 2 * Real.pi / omega := by
    have : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right this hw.le
  have h_eq1 : Set.EqOn (fnB_piecewiseSin A omega R_f R_r)
      (fun t => (A / R_f) * Real.sin (omega * t)) (Set.uIcc 0 (Real.pi / omega)) := by
    intro t ht
    rw [Set.uIcc_of_le hpi_w] at ht
    have hsin : 0 ≤ Real.sin (omega * t) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw.le ht.1)
      have := mul_le_mul_of_nonneg_left ht.2 hw.le
      rwa [mul_div_cancel₀ _ hw.ne'] at this
    unfold fnB_piecewiseSin
    rw [if_pos hsin]; ring
  have h_eq2 : Set.EqOn (fnB_piecewiseSin A omega R_f R_r)
      (fun t => (A / R_r) * Real.sin (omega * t)) (Set.uIcc (Real.pi / omega) (2 * Real.pi / omega)) := by
    intro t ht
    rw [Set.uIcc_of_le h2pi_w] at ht
    unfold fnB_piecewiseSin
    by_cases hsin : 0 ≤ Real.sin (omega * t)
    · -- On [pi/omega, 2*pi/omega], sin(omega*t) <= 0, so sin(omega*t) = 0
      have hle0 : Real.sin (omega * t) ≤ 0 := by
        have hlo : Real.pi ≤ omega * t := by
          have := mul_le_mul_of_nonneg_left ht.1 hw.le
          rwa [mul_div_cancel₀ _ hw.ne'] at this
        have hhi : omega * t ≤ 2 * Real.pi := by
          have := mul_le_mul_of_nonneg_left ht.2 hw.le
          rwa [mul_div_cancel₀ _ hw.ne'] at this
        have hsub : 0 ≤ omega * t - Real.pi := by linarith
        have hsub_pi : omega * t - Real.pi ≤ Real.pi := by linarith
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi hsub hsub_pi
        rw [Real.sin_sub_pi] at hs
        linarith
      have hzero : Real.sin (omega * t) = 0 := le_antisymm hle0 hsin
      rw [if_pos hsin]; simp [hzero]
    · rw [if_neg hsin]; ring
  have hint_sin1 : IntervalIntegrable (fun t => (A / R_f) * Real.sin (omega * t))
      MeasureTheory.volume 0 (Real.pi / omega) :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_sin2 : IntervalIntegrable (fun t => (A / R_r) * Real.sin (omega * t))
      MeasureTheory.volume (Real.pi / omega) (2 * Real.pi / omega) :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fnB_piecewiseSin A omega R_f R_r)
      MeasureTheory.volume 0 (Real.pi / omega) :=
    hint_sin1.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      fun t ht => (h_eq1 (Set.uIoc_subset_uIcc ht)).symm)
  have hint2 : IntervalIntegrable (fnB_piecewiseSin A omega R_f R_r)
      MeasureTheory.volume (Real.pi / omega) (2 * Real.pi / omega) :=
    hint_sin2.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      fun t ht => (h_eq2 (Set.uIoc_subset_uIcc ht)).symm)
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi / omega), fnB_piecewiseSin A omega R_f R_r t) =
      (∫ t in (0 : ℝ)..(Real.pi / omega), fnB_piecewiseSin A omega R_f R_r t) +
      (∫ t in (Real.pi / omega)..(2 * Real.pi / omega), fnB_piecewiseSin A omega R_f R_r t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [hsplit, intervalIntegral.integral_congr h_eq1, intervalIntegral.integral_congr h_eq2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h_sin_int, h_sin_int]
  have hm1 : omega * (Real.pi / omega) = Real.pi := mul_div_cancel₀ Real.pi hw.ne'
  have hm2 : omega * (2 * Real.pi / omega) = 2 * Real.pi := mul_div_cancel₀ (2 * Real.pi) hw.ne'
  rw [mul_zero, hm1, hm2, Real.cos_zero, Real.cos_pi, Real.cos_two_pi]
  refine ⟨by ring, ?_⟩
  have hinv : 1 / R_r < 1 / R_f := one_div_lt_one_div_of_lt hRf hRr
  have hdiff : 0 < 1 / R_f - 1 / R_r := sub_pos.mpr hinv
  positivity

theorem suiteB_thm09_indexed_unique_pos
    (n : ℕ) (a b c R delta_c : Fin n → ℝ) (y0 : ℝ)
    (hP : 0 < y0)
    (ha : ∀ i, 0 < a i)
    (hR : ∀ i, fnB_minShift (a i) (b i) (c i) + delta_c i < R i) :
    ∀ i, ∃! m : ℝ, fnB_shiftedCubic (a i) (b i) (c i - delta_c i) (R i) m = y0 ∧ 0 < m := by
  intro i
  have hR_s : fnB_minShift (a i) (b i) (c i - delta_c i) < R i := by
    unfold fnB_minShift at *
    linarith [hR i]
  obtain ⟨hmono, hexu⟩ := suiteB_thm07_shifted_bijective (a i) (b i) (c i - delta_c i) (R i) (ha i) hR_s
  obtain ⟨m, hm_eq, hm_uniq⟩ := hexu y0
  have h0 : fnB_shiftedCubic (a i) (b i) (c i - delta_c i) (R i) 0 = 0 := by
    unfold fnB_shiftedCubic fnB_cubic; ring
  have hm_pos : 0 < m := by
    have hlt : fnB_shiftedCubic (a i) (b i) (c i - delta_c i) (R i) 0 <
        fnB_shiftedCubic (a i) (b i) (c i - delta_c i) (R i) m := by
      rw [h0, hm_eq]; exact hP
    exact hmono.lt_iff_lt.mp hlt
  exact ⟨m, ⟨hm_eq, hm_pos⟩, fun m' ⟨hm'_eq, _⟩ => hm_uniq m' hm'_eq⟩

theorem suiteB_thm10_seriesMargin_mono (w0 w1 R0 s0 K_f K_r : ℝ)
    (hq : 0 < w0) (hR0 : 0 < R0) (hS : 0 < s0) (hKf : 0 < K_f) (hKr : K_f < K_r) :
    StrictMono (fnB_seriesMargin w0 w1 R0 s0 K_f K_r) := by
  have hser := suiteB_thm02_powSeries_mono K_f K_r hKf hKr
  intro N1 N2 hlt
  have hS_pos : 0 < fnB_powSeries K_f K_r N1 := by
    rw [hser.1 N1]; exact pow_pos (div_pos (lt_trans hKf hKr) hKf) N1
  have hS_lt : fnB_powSeries K_f K_r N1 < fnB_powSeries K_f K_r N2 := hser.2 hlt
  have hR1 : 0 < R0 * fnB_powSeries K_f K_r N1 := mul_pos hR0 hS_pos
  have hR2 : R0 * fnB_powSeries K_f K_r N1 < R0 * fnB_powSeries K_f K_r N2 :=
    mul_lt_mul_of_pos_left hS_lt hR0
  have hR2_pos : 0 < R0 * fnB_powSeries K_f K_r N2 := lt_trans hR1 hR2
  unfold fnB_seriesMargin
  have hs1 : (R0 * fnB_powSeries K_f K_r N1 - s0) / (R0 * fnB_powSeries K_f K_r N1) =
      1 - s0 / (R0 * fnB_powSeries K_f K_r N1) := by field_simp [hR1.ne']
  have hs2 : (R0 * fnB_powSeries K_f K_r N2 - s0) / (R0 * fnB_powSeries K_f K_r N2) =
      1 - s0 / (R0 * fnB_powSeries K_f K_r N2) := by field_simp [hR2_pos.ne']
  rw [hs1, hs2]
  have hdiv : s0 / (R0 * fnB_powSeries K_f K_r N2) < s0 / (R0 * fnB_powSeries K_f K_r N1) :=
    div_lt_div_of_pos_left hS hR1 hR2
  nlinarith

end MathBoundsSuite
