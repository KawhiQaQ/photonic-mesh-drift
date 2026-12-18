import Mathlib

/-! K₀(2x) = ∫₀^∞ exp(-s²-(x/s)²) ds/s. All estimates below
use this integral as the definition, including the on-site normalization. -/
namespace PhotonicMesh.Heat
noncomputable section
open MeasureTheory Set Real Filter

def weight (x s : ℝ) := exp (-s^2 - (x/s)^2) / s
def mass (x : ℝ) := ∫ s in Ioi (0:ℝ), weight x s

lemma wpos (x : ℝ) {s : ℝ} (hs : 0 < s) : 0 < weight x s := by
  unfold weight
  positivity

lemma cap {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    weight x s ≤ x⁻¹ * exp (-s^2) := by
  have he : x/s ≤ exp ((x/s)^2) := by
    nlinarith [Real.add_one_le_exp ((x/s)^2), sq_nonneg (x/s - 1/2)]
  unfold weight
  rw [Real.exp_sub]
  field_simp
  rw [div_pow] at he
  linarith [(div_le_iff₀ hs).mp he]

theorem weight_int {x : ℝ} (hx : 0 < x) : IntegrableOn (weight x) (Ioi 0) := by
  have hg : Integrable (fun s : ℝ => exp (-s^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) (by norm_num))
  apply (hg.integrableOn.const_mul x⁻¹).mono'
  · unfold weight; exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (wpos x hs).le]
    exact cap hs hx

private lemma split_at {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hi : IntegrableOn f (Ioi a)) :
    (∫ s in Ioi a, f s) = (∫ s in Ioc a b, f s) + ∫ s in Ioi b, f s := by
  have hu : Ioc a b ∪ Ioi b = Ioi a := by ext x; simp; grind
  have hd : Disjoint (Ioc a b) (Ioi b) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact (not_lt.mpr hx.2) hx'
  have hh := setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi h))
  rw [hu] at hh
  exact hh

lemma log_segment {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ s in Ioc r 1, s⁻¹) = -log r := by
  rw [← intervalIntegral.integral_of_le hr1, integral_inv, one_div, log_inv]
  rw [uIcc_of_le hr1]
  exact fun h => (not_le.mpr hr) h.1

lemma inv_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s⁻¹) (Ioc r 1) := by
  have h : ContinuousOn (fun s : ℝ => s⁻¹) (Icc r 1) :=
    continuousOn_id.inv₀ (fun _ hs => ne_of_gt (hr.trans_le hs.1))
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem mass_upper {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) :
    mass (b*r) ≤ b⁻¹ - log r + exp (-1) := by
  have hi := weight_int (mul_pos hb hr)
  have hi' := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hi'' := hi'.mono_set (Ioi_subset_Ioi hr1)
  have hs : (∫ s in Ioc 0 r, weight (b*r) s) ≤ b⁻¹ := by
    calc
      _ ≤ ∫ _s in Ioc (0:ℝ) r, (b*r)⁻¹ := by
        apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
        intro s h
        exact (cap h.1 (mul_pos hb hr)).trans
          (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
      _ = _ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hr.le, smul_eq_mul]
        field_simp
  have hm : (∫ s in Ioc r 1, weight (b*r) s) ≤ -log r := by
    rw [← log_segment hr hr1]
    apply setIntegral_mono_on (hi'.mono_set Ioc_subset_Ioi_self)
      (inv_integrable hr) measurableSet_Ioc
    intro s h
    unfold weight
    rw [← one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (hr.trans h.1).le
  have ht : (∫ s in Ioi 1, weight (b*r) s) ≤ exp (-1) := by
    rw [← integral_exp_neg_Ioi]
    apply setIntegral_mono_on hi'' (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi
    intro s h
    have hs : 1 < s := h
    unfold weight
    exact (div_le_self (exp_pos _).le hs.le).trans (Real.exp_le_exp.mpr (by nlinarith))
  unfold mass
  rw [split_at hr.le hi, split_at hr1 hi']
  linarith

theorem mass_lower {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) :
    exp (-1-b^2) * (-log r) ≤ mass (b*r) := by
  have hi := weight_int (mul_pos hb hr)
  have hi' := hi.mono_set (Ioi_subset_Ioi hr.le)
  rw [← log_segment hr hr1, ← integral_const_mul]
  calc
    _ ≤ ∫ s in Ioc r 1, weight (b*r) s := by
      apply setIntegral_mono_on ((inv_integrable hr).const_mul _)
        (hi'.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro s h
      have hs := hr.trans h.1
      have hb' : b*r/s ≤ b := by rw [div_le_iff₀ hs]; gcongr; exact h.1.le
      have hsq := pow_le_pow_left₀ (by positivity) hb' 2
      unfold weight
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith [h.2])) hs.le
    _ ≤ mass (b*r) := by
      apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (wpos _ hs).le
      · exact Filter.Eventually.of_forall (fun _ h => hr.trans h.1)

theorem normalization {b n : ℝ} (hb : 0 < b) (hn : 1 ≤ n) :
    exp (-1-b^2) * log n ≤ mass (b/n) ∧
    mass (b/n) ≤ b⁻¹ + log n + exp (-1) := by
  have hp : 0 < n := by linarith
  have hi : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  simpa only [log_inv, neg_neg, ← div_eq_mul_inv, sub_neg_eq_add] using
    And.intro (mass_lower hb (inv_pos.mpr hp) hi) (mass_upper hb (inv_pos.mpr hp) hi)


open Finset in
lemma log_sum (n : ℕ) :
    ∑ j ∈ range n, (log n - log ((j:ℝ)+1)) ≤ (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    rw [sub_self, add_zero]
    by_cases hz : n = 0
    · simp [hz]
    have hn : 0 < (n:ℝ) := by positivity
    have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hn.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hn.le
    have eq : (n:ℝ)*(((n:ℝ)+1)/n-1) = 1 := by field_simp; ring
    rw [eq] at hh
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ih ⊢
    linarith

open Finset in
theorem column_mass {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ j ∈ range n, mass (b * (((j:ℝ)+1)/n))) ≤
      n * (b⁻¹ + exp (-1) + 1) := by
  calc
    _ ≤ ∑ j ∈ range n, ((b⁻¹ + exp (-1)) + (log n - log ((j:ℝ)+1))) := by
      apply sum_le_sum
      intro j hj
      have hn' := mem_range.mp hj
      have hn : (j:ℝ)+1 ≤ n := by exact_mod_cast hn'
      have hpos : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      have h := mass_upper hb (show 0 < ((j:ℝ)+1)/n by positivity)
        ((div_le_one hpos).mpr hn)
      rw [log_div (by positivity) hpos.ne'] at h
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith [log_sum n]

end
end PhotonicMesh.Heat
