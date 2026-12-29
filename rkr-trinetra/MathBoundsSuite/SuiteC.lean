import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Suite C: Quadratic Inversion, Bilinear Optima, Interval Bounds, and Ratio Inequalities over `ℝ` -/


namespace MathBoundsSuite

noncomputable def fnC_quad (C rho omega R : ℝ) : ℝ :=
  C * rho * omega ^ 2 * R ^ 2

noncomputable def fnC_sqrtInv (s0 C rho R : ℝ) : ℝ :=
  Real.sqrt (s0 / (C * rho * R ^ 2))

noncomputable def fnC_linDiff (mu v_f v_d h : ℝ) : ℝ :=
  mu * (v_f - v_d) / h

noncomputable def fnC_bilin (a0 mu v_f v_d h : ℝ) : ℝ :=
  a0 * fnC_linDiff mu v_f v_d h * v_d

noncomputable def fnC_frac (v_f v_d : ℝ) : ℝ :=
  v_d / v_f

noncomputable def fnC_ratioOverCube (a0 mu c0 v_f v_d h : ℝ) : ℝ :=
  fnC_bilin a0 mu v_f v_d h / (c0 * h * v_f ^ 3)

noncomputable def fnC_affinePlusQuad (h0 p1 p2 t rho omega R E : ℝ) : ℝ :=
  h0 * (1 + (p1 - p2) * t) + rho * omega ^ 2 * R ^ 3 / E

noncomputable def fnC_prodRatio (rho v_f omega R h mu : ℝ) : ℝ :=
  rho * (v_f - omega * R) * h / mu

theorem suiteC_thm01_quad_le_iff (s0 C rho omega R : ℝ)
    (hs : 0 ≤ s0) (hC : 0 < C) (hrho : 0 < rho) (hR : 0 < R) (hw : 0 ≤ omega) :
    fnC_quad C rho omega R ≤ s0 ↔ omega ≤ fnC_sqrtInv s0 C rho R := by
  unfold fnC_quad fnC_sqrtInv
  have hden : 0 < C * rho * R ^ 2 := by positivity
  have hrew : C * rho * omega ^ 2 * R ^ 2 = omega ^ 2 * (C * rho * R ^ 2) := by ring
  rw [hrew, ← le_div_iff₀ hden, Real.le_sqrt hw (div_nonneg hs hden.le), sq]

theorem suiteC_thm02_sqrtInv_ratio (s1 s2 C r1 r2 R : ℝ)
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hC : 0 < C) (hr1 : 0 < r1) (hr2 : 0 < r2) (hR : 0 < R) :
    fnC_sqrtInv s1 C r1 R / fnC_sqrtInv s2 C r2 R =
      Real.sqrt ((s1 / s2) * (r2 / r1)) := by
  unfold fnC_sqrtInv
  have hd1 : 0 ≤ s1 / (C * r1 * R ^ 2) := by positivity
  have hne : r2 ≠ 0 := hr2.ne'
  rw [← Real.sqrt_div hd1]
  congr 1
  field_simp [hs2.ne', hC.ne', hr1.ne', hne, hR.ne']
  ring

theorem suiteC_thm03_ratio_gt_three_halves (s1 s2 C r1 r2 R : ℝ)
    (hs2 : 0 < s2) (hs_ge : s2 ≤ s1) (hC : 0 < C)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hR : 0 < R)
    (hr_gt : (9 / 4 : ℝ) < r2 / r1) :
    (3 / 2 : ℝ) < fnC_sqrtInv s1 C r1 R / fnC_sqrtInv s2 C r2 R := by
  have hs1 : 0 < s1 := lt_of_lt_of_le hs2 hs_ge
  rw [suiteC_thm02_sqrtInv_ratio s1 s2 C r1 r2 R hs1 hs2 hC hr1 hr2 hR]
  have hrat : (1 : ℝ) ≤ s1 / s2 := (one_le_div hs2).2 hs_ge
  have hsq : ((3 / 2 : ℝ) ^ 2) < (s1 / s2) * (r2 / r1) := by nlinarith
  calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt ((s1 / s2) * (r2 / r1)) := Real.sqrt_lt_sqrt (by norm_num) hsq

theorem suiteC_thm04_bilin_unique_max (a0 mu v_f v_d h : ℝ)
    (hA : 0 < a0) (hmu : 0 < mu) (hvf : 0 < v_f) (hh : 0 < h) :
    fnC_bilin a0 mu v_f v_d h ≤ fnC_bilin a0 mu v_f (v_f / 2) h ∧
    (fnC_bilin a0 mu v_f v_d h = fnC_bilin a0 mu v_f (v_f / 2) h ↔
      v_d = v_f / 2) ∧
    fnC_frac v_f (v_f / 2) = 1 / 2 := by
  unfold fnC_bilin fnC_linDiff fnC_frac
  have hk : 0 < a0 * mu / h := by positivity
  have hid : a0 * (mu * (v_f - v_f / 2) / h) * (v_f / 2) - a0 * (mu * (v_f - v_d) / h) * v_d =
      (a0 * mu / h) * (v_d - v_f / 2) ^ 2 := by
    field_simp [hh.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · have hnn : 0 ≤ (a0 * mu / h) * (v_d - v_f / 2) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have h0 : (a0 * mu / h) * (v_d - v_f / 2) ^ 2 = 0 := by linarith
      have hsq0 : (v_d - v_f / 2) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hk.ne'
      have hlin : v_d - v_f / 2 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro hv; rw [hv]
  · field_simp [hvf.ne']; ring

theorem suiteC_thm05_bilin_strictAnti_denom (a0 mu v_f v_d h1 h2 : ℝ)
    (hA : 0 < a0) (hmu : 0 < mu) (hvd : 0 < v_d) (h_lt : v_d < v_f)
    (hh1 : 0 < h1) (hh : h1 < h2) :
    fnC_bilin a0 mu v_f v_d h2 < fnC_bilin a0 mu v_f v_d h1 := by
  unfold fnC_bilin fnC_linDiff
  have hnum : 0 < a0 * mu * (v_f - v_d) * v_d := by
    have : 0 < v_f - v_d := sub_pos.mpr h_lt
    positivity
  have hrew1 : a0 * (mu * (v_f - v_d) / h1) * v_d = (a0 * mu * (v_f - v_d) * v_d) / h1 := by ring
  have hrew2 : a0 * (mu * (v_f - v_d) / h2) * v_d = (a0 * mu * (v_f - v_d) * v_d) / h2 := by ring
  rw [hrew1, hrew2]
  exact div_lt_div_of_pos_left hnum hh1 hh

theorem suiteC_thm06_ratioOverCube_lt
    (a0 mu c0 v_f v_d h d0 : ℝ)
    (hA : 0 < a0) (hmu : 0 < mu) (hc : 0 < c0)
    (hvd : 0 < v_d) (h_lt : v_d < v_f) (hdel : 0 < d0) (hgt : 2 * d0 < h) :
    fnC_ratioOverCube a0 mu c0 v_f v_d h /
      fnC_ratioOverCube a0 mu c0 v_f v_d (2 * d0) = (2 * d0 / h) ^ 2 ∧
    fnC_ratioOverCube a0 mu c0 v_f v_d h <
      fnC_ratioOverCube a0 mu c0 v_f v_d (2 * d0) := by
  unfold fnC_ratioOverCube fnC_bilin fnC_linDiff
  have hvf : 0 < v_f := lt_trans hvd h_lt
  have hh : 0 < h := by linarith
  have h2d : 0 < 2 * d0 := by linarith
  have hsub : 0 < v_f - v_d := sub_pos.mpr h_lt
  have hrat : (a0 * (mu * (v_f - v_d) / h) * v_d / (c0 * h * v_f ^ 3)) /
      (a0 * (mu * (v_f - v_d) / (2 * d0)) * v_d / (c0 * (2 * d0) * v_f ^ 3)) =
      (2 * d0 / h) ^ 2 := by
    field_simp [hA.ne', hmu.ne', hc.ne', hvd.ne', hvf.ne', hsub.ne', hh.ne', h2d.ne']
    ring
  refine ⟨hrat, ?_⟩
  have hbase_pos : 0 < a0 * (mu * (v_f - v_d) / (2 * d0)) * v_d / (c0 * (2 * d0) * v_f ^ 3) := by
    positivity
  have hlt1 : (2 * d0 / h) ^ 2 < 1 := by
    have h1 : 2 * d0 / h < 1 := (div_lt_one hh).2 hgt
    have h0 : 0 ≤ 2 * d0 / h := div_nonneg h2d.le hh.le
    nlinarith
  have hdiv_lt : (a0 * (mu * (v_f - v_d) / h) * v_d / (c0 * h * v_f ^ 3)) /
      (a0 * (mu * (v_f - v_d) / (2 * d0)) * v_d / (c0 * (2 * d0) * v_f ^ 3)) < 1 := by
    rw [hrat]; exact hlt1
  exact (div_lt_one hbase_pos).mp hdiv_lt

theorem suiteC_thm07_affine_upper_Icc
    (h0 p1 p2 t_lo t_hi t rho omega R E m1 m2 d0 : ℝ)
    (hh0 : 0 < h0)
    (hT : t ∈ Set.Icc t_lo t_hi)
    (h_b1 : h0 * |p1 - p2| * max |t_lo| |t_hi| ≤ m1)
    (h_b2 : rho * omega ^ 2 * R ^ 3 / E ≤ m2)
    (h_b3 : h0 + m1 + m2 ≤ 2 * d0) :
    fnC_affinePlusQuad h0 p1 p2 t rho omega R E ≤ 2 * d0 := by
  unfold fnC_affinePlusQuad
  have hTabs : |t| ≤ max |t_lo| |t_hi| := by
    rw [abs_le]
    have hlo : -max |t_lo| |t_hi| ≤ t_lo := by
      have : -|t_lo| ≤ t_lo := neg_abs_le t_lo
      have : |t_lo| ≤ max |t_lo| |t_hi| := le_max_left _ _
      linarith
    have hhi : t_hi ≤ max |t_lo| |t_hi| :=
      le_trans (le_abs_self t_hi) (le_max_right _ _)
    exact ⟨le_trans hlo hT.1, le_trans hT.2 hhi⟩
  have hterm : h0 * ((p1 - p2) * t) ≤
      h0 * |p1 - p2| * max |t_lo| |t_hi| := by
    have h1 : (p1 - p2) * t ≤ |(p1 - p2) * t| :=
      le_abs_self _
    rw [abs_mul] at h1
    have h2 : |p1 - p2| * |t| ≤
        |p1 - p2| * max |t_lo| |t_hi| :=
      mul_le_mul_of_nonneg_left hTabs (abs_nonneg _)
    have h3 : h0 * ((p1 - p2) * t) ≤
        h0 * (|p1 - p2| * max |t_lo| |t_hi|) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) hh0.le
    linarith
  linarith

theorem suiteC_thm08_affine_lower_gt
    (h0 p1 p2 t rho omega R E d0 : ℝ)
    (hh0 : 0 < h0) (hp : p2 < p1)
    (hq0 : 0 ≤ rho * omega ^ 2 * R ^ 3 / E)
    (hT : (2 * d0 - h0) / (h0 * (p1 - p2)) < t) :
    2 * d0 < fnC_affinePlusQuad h0 p1 p2 t rho omega R E := by
  unfold fnC_affinePlusQuad
  have hden : 0 < h0 * (p1 - p2) := mul_pos hh0 (sub_pos.mpr hp)
  have h1 : 2 * d0 - h0 < t * (h0 * (p1 - p2)) :=
    (div_lt_iff₀ hden).mp hT
  nlinarith

theorem suiteC_thm09_band_iff_and_lb (a0 mu v_f v_d h eps : ℝ)
    (hA : 0 < a0) (hmu : 0 < mu) (hvf : 0 < v_f) (hh : 0 < h) (heps : 0 ≤ eps) :
    ((4 / 5 : ℝ) ≤ fnC_frac v_f v_d ∧ 0 < fnC_linDiff mu v_f v_d h ↔
      (4 / 5 : ℝ) * v_f ≤ v_d ∧ v_d < v_f) ∧
    ((4 / 5 : ℝ) * v_f ≤ v_d → v_d ≤ v_f - eps →
      (4 / 5 : ℝ) * a0 * mu * v_f * eps / h ≤ fnC_bilin a0 mu v_f v_d h) := by
  constructor
  · unfold fnC_frac fnC_linDiff
    constructor
    · rintro ⟨hf, hg⟩
      refine ⟨(le_div_iff₀ hvf).mp hf, ?_⟩
      have hnum : 0 < mu * (v_f - v_d) := (div_pos_iff_of_pos_right hh).mp hg
      have hsub : 0 < v_f - v_d := (mul_pos_iff_of_pos_left hmu).mp hnum
      linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨(le_div_iff₀ hvf).mpr hlo, ?_⟩
      have hsub : 0 < v_f - v_d := sub_pos.mpr hhi
      positivity
  · intro hlo hhi
    unfold fnC_bilin fnC_linDiff
    have h_lt : eps ≤ v_f - v_d := by linarith
    have hprod : (4 / 5 : ℝ) * v_f * eps ≤ v_d * (v_f - v_d) := by nlinarith
    have hk : 0 ≤ a0 * mu / h := by positivity
    have hrew : a0 * (mu * (v_f - v_d) / h) * v_d = (a0 * mu / h) * (v_d * (v_f - v_d)) := by ring
    have hrew2 : (4 / 5 : ℝ) * a0 * mu * v_f * eps / h = (a0 * mu / h) * ((4 / 5 : ℝ) * v_f * eps) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_left hprod hk

theorem suiteC_thm10_min_upper_iff
    (rho v_f omega R h mu b0 d0 : ℝ)
    (hrho : 0 < rho) (h_lt : omega * R < v_f) (hmu : 0 < mu) :
    (fnC_prodRatio rho v_f omega R h mu ≤ b0 ∧ h ≤ 2 * d0) ↔
    h ≤ min (b0 * mu / (rho * (v_f - omega * R))) (2 * d0) := by
  unfold fnC_prodRatio
  have hrv : 0 < rho * (v_f - omega * R) := mul_pos hrho (sub_pos.mpr h_lt)
  rw [le_min_iff, div_le_iff₀ hmu, le_div_iff₀ hrv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

end MathBoundsSuite
