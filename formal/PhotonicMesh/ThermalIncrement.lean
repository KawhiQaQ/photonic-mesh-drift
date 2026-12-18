import PhotonicMesh.ThermalMass

/-! An additive rather than multiplicative remainder at the logarithmic
singularity. The additive bound survives taking covariance differences. -/
namespace PhotonicMesh.Heat
noncomputable section
open Real MeasureTheory Set

lemma inv_tail {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s => x * (s^2)⁻¹) (Ioi x) ∧
    (∫ s in Ioi x, x * (s^2)⁻¹) = 1 := by
  have hh : (fun s : ℝ => (s^2)⁻¹) = fun s : ℝ => s ^ (-(2:ℝ)) := by
    funext s
    rw [show -(2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
    norm_num
  have hp : (fun s : ℝ => x * (s^2)⁻¹) = fun s : ℝ => x * s ^ (-(2:ℝ)) := by
    funext s
    exact congrArg (x * ·) (congrFun hh s)
  rw [hp]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) hx).const_mul _
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp

theorem additive_lower {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    -log x - 2 ≤ mass x := by
  have hw := weight_int hx
  have hw' := hw.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx.le) :
    Ioc x 1 ⊆ Ioi 0)
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc x 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have ht := inv_tail hx
  have he : (∫ s in Ioc x 1, s⁻¹) ≤
      ∫ s in Ioc x 1, weight x s + 1 + x*(s^2)⁻¹ := by
    refine setIntegral_mono_on (inv_integrable hx)
      ((hw'.add h1).add (ht.1.mono_set Ioc_subset_Ioi_self)) measurableSet_Ioc ?_
    intro s hs
    have hs' : 0 < s := hx.trans hs.1
    have hsq : (x/s)^2 ≤ x/s := by
      nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ x/s)
        ((div_le_one hs').mpr hs.1.le)]
    have haux := Real.add_one_le_exp (-s^2-(x/s)^2)
    have hall : 1 ≤ exp (-s^2-(x/s)^2) + s + x/s := by nlinarith [hs.2]
    unfold weight
    field_simp
    field_simp at hall
    linarith
  have hws : IntegrableOn (fun s => weight x s + 1) (Ioc x 1) := hw'.add h1
  rw [log_segment hx h, integral_add hws (ht.1.mono_set Ioc_subset_Ioi_self),
    integral_add hw' h1, setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul] at he
  have hwlt : (∫ s in Ioc x 1, weight x s) ≤ mass x := by
    apply setIntegral_mono_set hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (wpos _ hs).le
    · exact Filter.Eventually.of_forall (fun _ hs => hx.trans hs.1)
  have htl : (∫ s in Ioc x 1, x * (s^2)⁻¹) ≤ 1 := by
    rw [← ht.2]
    exact setIntegral_mono_set ht.1 (Filter.Eventually.of_forall (fun s => by positivity))
      (Filter.Eventually.of_forall fun _ hs => hs.1)
  linarith

theorem additive_bounds {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    |mass x + log x| ≤ 2 := by
  have hh := mass_upper (b:=1) (by norm_num) hx h
  rw [one_mul,inv_one] at hh
  exact abs_le.mpr ⟨by linarith [additive_lower hx h],
    by linarith [exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]⟩

theorem increment_bound {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ mass x - mass y ∧ mass x - mass y ≤ 4 + log (y/x) := by
  have hy := hx.trans_le hxy
  have mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : mass t ≤ mass s := by
    apply setIntegral_mono_on (weight_int (hs.trans_le hst)) (weight_int hs) measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    unfold weight
    apply div_le_div_of_nonneg_right _ hr'.le
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ (by positivity : 0 ≤ s/r) (div_le_div_of_nonneg_right hst hr'.le) 2
    linarith
  have hnn : 0 ≤ mass y := setIntegral_nonneg measurableSet_Ioi fun _ hs => (wpos _ hs).le
  refine ⟨sub_nonneg.mpr (mono hx hxy),?_⟩
  rw [log_div hy.ne' hx.ne']
  by_cases h : x ≤ 1
  · have hu := (abs_le.mp (additive_bounds hx h)).2
    by_cases h' : y ≤ 1
    · linarith [additive_lower hy h']
    · linarith [Real.log_nonneg (le_of_not_ge h')]
  · have hu := (abs_le.mp (additive_bounds (x:=1) (by norm_num) le_rfl)).2
    rw [log_one] at hu
    linarith [mono (by norm_num : (0:ℝ) < 1) (le_of_not_ge h), Real.log_le_log hx hxy]

end
end PhotonicMesh.Heat
