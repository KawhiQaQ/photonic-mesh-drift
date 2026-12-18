import PhotonicMesh.ThermalIncrement
import PhotonicMesh.MeshScaling

/-! Changing the microscopic cutoff at matched drive. The Loewner order
survives screen projection. A summable lag bound controls the size correction. -/
namespace PhotonicMesh.Probe
noncomputable section
open MeasureTheory Real Set Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem cutoff_psd {b d A : ℝ} (hb : 0 < b) (hbd : b ≤ d) (ha : 0 ≤ A)
    (x y : ι → ℝ) :
    nonnegative (fun i j => mix (Heat.weight b) A x y i j - mix (Heat.weight d) A x y i j) := by
  intro w
  have h := q_integral (Heat.weight_int hb) ha x y w
  have h' := q_integral (Heat.weight_int (hb.trans_le hbd)) ha x y w
  suffices hc : qform (mix (Heat.weight d) A x y) w ≤ qform (mix (Heat.weight b) A x y) w by
    simp only [qform, mul_sub, sum_sub_distrib]
    exact sub_nonneg.mpr hc
  rw [← h.2, ← h'.2]
  apply setIntegral_mono_on h'.1 h.1 measurableSet_Ioi
  intro s hs
  have hp := Set.mem_Ioi.mp hs
  apply mul_le_mul_of_nonneg_right _ (gauss_nonnegative _ _ (by positivity) _)
  unfold Heat.weight
  gcongr

omit [Fintype ι] [Fintype κ] in
private lemma slope {x y s : ℝ} (hx : 0 < x) (h : x ≤ y) (hs : 0 < s) :
    Heat.weight x s - Heat.weight y s ≤
    (y^2-x^2) * exp (-(x/s)^2) / s^3 := by
  have hd : 0 ≤ y^2-x^2 := by nlinarith
  have hw : 0 ≤ (y^2-x^2)/s^2 := by positivity
  have hh := add_one_le_exp (-((y^2-x^2)/s^2))
  have he : exp (-s^2-(y/s)^2) =
      exp (-s^2-(x/s)^2) * exp (-((y^2-x^2)/s^2)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  unfold Heat.weight
  rw [he,← sub_div,← mul_one_sub]
  calc
    _ ≤ exp (-(x/s)^2) * ((y^2-x^2)/s^2) / s := by
      apply div_le_div_of_nonneg_right _ hs.le
      calc
        _ ≤ exp (-s^2-(x/s)^2) * ((y^2-x^2)/s^2) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hw
    _ = _ := by ring

theorem cutoff_scalar {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    Heat.mass x - Heat.mass y ≤ 3 * (y^2-x^2) / x^2 := by
  have hd : 0 ≤ y^2-x^2 := by nlinarith
  let f := fun s => Heat.weight x s - Heat.weight y s
  have hi : IntegrableOn f (Set.Ioi 0) :=
    (Heat.weight_int hx).sub (Heat.weight_int (hx.trans_le h))
  have h₁ := hi.mono_set (Ioc_subset_Ioi_self : Set.Ioc 0 x ⊆ Set.Ioi 0)
  have h₂ := hi.mono_set (Ioi_subset_Ioi hx.le)
  have h₃ : (∫ s in Set.Ioc 0 x, f s) ≤ 2*(y^2-x^2)/x^2 := by
    calc
      _ ≤ ∫ _s in Set.Ioc (0:ℝ) x, 2*(y^2-x^2)/x^3 := by
        apply setIntegral_mono_on h₁ (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
        intro s hs
        have hp : 0 < s := hs.1
        apply (slope hx h hp).trans
        have hh (t : ℝ) : t^3 ≤ 2 * exp (t^2) := by
          have hsq := pow_le_pow_left₀ (by positivity) (add_one_le_exp (t^2/2)) 2
          rw [← exp_nat_mul, show ((2:ℕ):ℝ)*(t^2/2) = t^2 by push_cast; ring] at hsq
          nlinarith [sq_nonneg (t^2-t)]
        have hb : exp (-(x/s)^2)/s^3 ≤ 2/x^3 := by
          rw [exp_neg]
          have ha := hh (x/s)
          rw [div_pow] at ha
          field_simp
          rw [div_pow] at ha
          linarith [(div_le_iff₀ (by positivity : 0 < s^3)).mp ha]
        simpa only [← mul_div_assoc, mul_comm (y^2-x^2) 2] using
          mul_le_mul_of_nonneg_left hb hd
      _ = _ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hx.le, smul_eq_mul]
        field_simp
  have h₄ : (∫ s in Set.Ioi x, f s) ≤ (y^2-x^2)/x^2 := by
    obtain ⟨ht,ht'⟩ := Heat.inv_tail hx
    calc
      _ ≤ ∫ s in Set.Ioi x, (y^2-x^2)/x^2 * (x * (s^2)⁻¹) := by
        apply setIntegral_mono_on h₂ (ht.const_mul _) measurableSet_Ioi
        intro s hs
        have hp := hx.trans (Set.mem_Ioi.mp hs)
        apply (slope hx h hp).trans
        have ht : x/s ≤ exp ((x/s)^2) := by
          nlinarith [add_one_le_exp ((x/s)^2), sq_nonneg (x/s-1/2)]
        have hb : exp (-(x/s)^2)/s^3 ≤ 1/(x*s^2) := by
          rw [exp_neg]
          field_simp
          rw [div_pow] at ht
          linarith [(div_le_iff₀ hp).mp ht]
        convert mul_le_mul_of_nonneg_left hb hd using 1 <;> field_simp
      _ = _ := by rw [integral_const_mul, ht',mul_one]
  have hu : Set.Ioc 0 x ∪ Set.Ioi x = Set.Ioi 0 := by ext s; simp; grind
  have he := setIntegral_union (show Disjoint (Set.Ioc 0 x) (Set.Ioi x) by
    rw [Set.disjoint_left]; intro i hi hj; exact not_lt.mpr hi.2 hj) measurableSet_Ioi h₁ h₂
  rw [hu] at he
  unfold Heat.mass
  rw [← integral_sub (Heat.weight_int hx) (Heat.weight_int (hx.trans_le h))]
  change (∫ s in Set.Ioi 0, f s) ≤ _
  rw [he]
  exact (add_le_add h₃ h₄).trans (by apply le_of_eq; ring)

def lag (b d c : ℝ) (t : ℕ) := 3*(d^2-b^2)/(b^2+c^2*(t:ℝ)^2)

def loss (n : ℕ) (b d c : ℝ) (i j : Grid n) :=
  mix (Heat.weight (b/n)) (c^2) time height i j -
    mix (Heat.weight (d/n)) (c^2) time height i j

lemma lag_sum {b d c : ℝ} (hb : 0 < b) (h : b ≤ d) (hc : 0 < c) (n : ℕ) :
    (∑ j ∈ range n, lag b d c (j+1)) ≤ 6*(d^2-b^2)/c^2 := by
  have hd : 0 ≤ d^2-b^2 := by nlinarith
  have hs (m : ℕ) : ∑ j ∈ range m, (1/((j:ℝ)+1) - 1/((j:ℝ)+2)) = 1-1/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,ih]
      push_cast
      rw [show (m:ℝ)+1+1 = m+2 by ring]
      ring
  calc
    _ ≤ ∑ j ∈ range n, 6*(d^2-b^2)/c^2 * (1/((j:ℝ)+1) - 1/((j:ℝ)+2)) := by
      refine sum_le_sum fun j _ => ?_
      unfold lag
      push_cast
      calc
        _ ≤ 3*(d^2-b^2)/(c^2*((j:ℝ)+1)^2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact le_add_of_nonneg_left (sq_nonneg _)
        _ = 6*(d^2-b^2)/c^2 * (1/(2*((j:ℝ)+1)^2)) := by field_simp; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          field_simp
          linarith [Nat.cast_nonneg (α:=ℝ) j]
    _ ≤ _ := by rw [← mul_sum,hs]; exact mul_le_of_le_one_right (by positivity) (by
                  have : 0 ≤ 1/((n:ℝ)+1) := by positivity
                  linarith)

theorem lag_bound {n : ℕ} {b d c : ℝ} (hb : 0 < b) (h : b ≤ d) (hc : 0 < c)
    (i j : Grid n) :
    0 ≤ loss n b d c i j ∧ loss n b d c i j ≤ lag b d c (Nat.dist i.1.val j.1.val) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.1.isLt)
  have sqdist : (((Nat.dist i.1.val j.1.val):ℝ)/n)^2 = (time i-time j)^2 := by
    unfold time Nat.dist
    rw [← sub_div]
    rcases le_total i.1.val j.1.val with h'|h'
    · rw [Nat.sub_eq_zero_of_le h', zero_add, Nat.cast_sub h', ← neg_sub, neg_div, neg_sq]
    · rw [Nat.sub_eq_zero_of_le h', add_zero, Nat.cast_sub h']
  let v := (time i-time j)^2 + (height i-height j)^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hl : (((Nat.dist i.1.val j.1.val):ℝ)/n)^2 ≤ v := by
    rw [sqdist]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hd : 0 ≤ d^2-b^2 := by nlinarith
  have hl' : √((b/n)^2+c^2*v) ≤ √((d/n)^2+c^2*v) := by gcongr
  have hp : 0 < √((b/n)^2+c^2*v) := by positivity
  unfold loss
  rw [bessel_mixture _ _ (sq_nonneg _),bessel_mixture _ _ (sq_nonneg _)]
  refine ⟨sub_nonneg.mpr (mass_anti hp hl'), (cutoff_scalar hp hl').trans ?_⟩
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity),add_sub_add_right_eq_sub]
  unfold lag
  apply le_trans (div_le_div_of_nonneg_left (by
    rw [div_pow,div_pow,← sub_div]; positivity)
      (show 0 < (b/n)^2+c^2*((Nat.dist i.1.val j.1.val:ℝ)/n)^2 by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sq_nonneg c))))
  exact le_of_eq (by field_simp)

theorem cutoff_total {n : ℕ} (hn : 0 < n) {b d c : ℝ}
    (hb : 0 < b) (h : b ≤ d) (hc : 0 < c)
    (G T : Grid n → Grid n → ℝ) (hg : OpticalGram G T)
    (R : ι → Grid n → ℝ) (P : κ → Grid n → ℝ)
    (hdec : ∀ i j, G i j - T i j =
      (∑ l, R l i * R l j) + ∑ l, P l i * P l j) :
    0 ≤ ∑ l, qform (loss n b d c) (R l) ∧
    (∑ l, qform (loss n b d c) (R l)) ≤
      (n:ℝ)^2 * (3*(d^2-b^2)/b^2 + 12*(d^2-b^2)/c^2)/2 := by
  have hd : 0 ≤ d^2-b^2 := by nlinarith
  have hl : ∀ j, 0 ≤ lag b d c j := fun j => by unfold lag; positivity
  have hp : nonnegative (loss n b d c) :=
    cutoff_psd (by positivity) (div_le_div_of_nonneg_right h (by positivity)) (sq_nonneg c) _ _
  refine ⟨sum_nonneg (fun _ _ => hp _), ?_⟩
  have eq : response G T (loss n b d c) =
      (∑ l, qform (loss n b d c) (R l)) + ∑ l, qform (loss n b d c) (P l) := by
    unfold response qform
    simp only [hdec,add_mul,sum_mul,sum_add_distrib]
    congr 1 <;> conv_rhs => rw [sum_comm]
    all_goals exact sum_congr rfl fun _ _ => sum_comm
  have hh := envelope hg (loss n b d c) (fun i j => (lag_bound hb h hc i j).1)
    (fun i j => lag b d c (Nat.dist i.val j.val)) (fun i j => (lag_bound hb h hc i j).2)
    (fun _ _ => hl _) (B:=3*(d^2-b^2)/b^2 + 12*(d^2-b^2)/c^2)
    (fun i => (radial_sum i _ hl).trans (by
      have he : lag b d c 0 = 3*(d^2-b^2)/b^2 := by simp [lag]
      rw [he]
      gcongr
      exact (mul_le_mul_of_nonneg_left (lag_sum hb h hc n) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by ring))))
  rw [eq] at hh
  exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => hp _))).trans hh

end
end PhotonicMesh.Probe
