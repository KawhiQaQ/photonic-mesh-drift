import PhotonicMesh.ConeGeometry
import PhotonicMesh.ThermalMass

/-! Positive Gaussian mixtures. Scale parameter A = 1/(4u²). The exponential
uses density exp(-s²) and the thermal mixture uses Heat.weight (b/n). -/
namespace PhotonicMesh.Probe
noncomputable section
open MeasureTheory Set Real Filter
variable {ι : Type*} [Fintype ι] {m : ℕ}

def mix (ρ : ℝ → ℝ) (A : ℝ) (x y : ι → ℝ) (i j : ι) :=
  ∫ s in Ioi (0:ℝ), ρ s * gauss (A/s^2) x y i j

omit [Fintype ι] in
lemma entry_int {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Ioi 0))
    {A : ℝ} (ha : 0 ≤ A) (x y : ι → ℝ) (i j : ι) :
    IntegrableOn (fun s => ρ s * gauss (A/s^2) x y i j) (Ioi 0) := by
  simp_rw [mul_comm (ρ _)]
  apply Integrable.bdd_mul (c:=1) hi
  · unfold gauss; exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with s
    unfold gauss
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

lemma q_integral {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Ioi 0))
    {A : ℝ} (ha : 0 ≤ A) (x y w : ι → ℝ) :
    IntegrableOn (fun s => ρ s * qform (gauss (A/s^2) x y) w) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), ρ s * qform (gauss (A/s^2) x y) w) = qform (mix ρ A x y) w := by
  let f (i j : ι) (s : ℝ) := w i * w j * (ρ s * gauss (A/s^2) x y i j)
  have h (i j : ι) : IntegrableOn (f i j) (Ioi 0) :=
    (entry_int hi ha x y i j).const_mul _
  have innerSum (i : ι) : IntegrableOn (fun s => ∑ j, f i j s) (Ioi 0) :=
    integrable_finsetSum _ (fun j _ => h i j)
  have eq : (fun s => ρ s * qform (gauss (A/s^2) x y) w) =
      (fun s => ∑ i, ∑ j, f i j s) := by
    funext s
    simp only [qform, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => innerSum i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => innerSum i)]
  unfold qform
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma pair_integral {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Ioi 0))
    {A : ℝ} (ha : 0 ≤ A) (x y : ι → ℝ) (w v : Fin m → ι → ℝ) (z : ι → ℝ) :
    IntegrableOn (fun s => ρ s * pairCost (gauss (A/s^2) x y) w v z) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), ρ s * pairCost (gauss (A/s^2) x y) w v z) =
      pairCost (mix ρ A x y) w v z := by
  have hw (j) := q_integral hi ha x y (w j-z)
  have hv (j) := q_integral hi ha x y (v j-z)
  unfold pairCost
  simp only [Finset.mul_sum, mul_add]
  have h (j) : IntegrableOn (fun s => ρ s * qform (gauss (A/s^2) x y) (w j-z) +
      ρ s * qform (gauss (A/s^2) x y) (v j-z)) (Ioi 0) := Integrable.add (hw j).1 (hv j).1
  refine ⟨integrable_finsetSum _ (fun i _ => h i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add (hw j).1 (hv j).1, (hw j).2, (hv j).2]

def testShift (A : ℝ) := 2 + 1024/A

theorem mixture_lower {n} (hn : 64 ≤ n)
    (w v : Fin (n/32) → Grid n → ℝ) (z : Grid n → ℝ)
    (hotCone : ∀ j, Cone j.val (w j)) (coldCone : ∀ j, Cone (n-1-j.val) (v j))
    {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Ioi 0)) (hp : ∀ s > 0, 0 ≤ ρ s)
    {q A : ℝ} (_hq : 0 ≤ q) (hb : ∀ s ∈ Ioc (1:ℝ) 2, q ≤ ρ s) (ha : 0 < A) :
    q * ((n:ℝ)^3 * (radius A (testShift A))^2 / 8388608) ≤
      pairCost (mix ρ A time height) w v z := by
  let F (s : ℝ) := ρ s * pairCost (gauss (A/s^2) time height) w v z
  have hI := pair_integral hi ha.le time height w v z
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hga := gauss_nonnegative (time (n:=n)) height (a:=A/s^2) (by positivity)
    exact mul_nonneg (hp s hs) (Finset.sum_nonneg fun _ _ => add_nonneg (hga _) (hga _))
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi (0:ℝ) := fun s hs => lt_trans (by norm_num : (0:ℝ) < 1) hs.1
  have hfloor (s : ℝ) (hs : s ∈ Ioc (1:ℝ) 2) :
      q * ((n:ℝ)^3 * (radius A (testShift A))^2 / 8388608) ≤ F s := by
    have hp₁ : 1 < s := hs.1
    have hp₂ : s ≤ 2 := hs.2
    have hpos : 0 < s := by linarith
    have ha₁ : A/4 ≤ A/s^2 := by gcongr; nlinarith
    have ha₂ : A/s^2 ≤ A := div_le_self ha.le (by nlinarith)
    have hR : 0 ≤ testShift A := by unfold testShift; positivity
    have hr : radius A (testShift A) ≤ radius (A/s^2) (testShift A) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg ha₂) (by positivity)
    have hd : 128 ≤ A/s^2*(testShift A/2-1) := by
      have he : testShift A/2-1 = 512/A := by unfold testShift; ring
      rw [he]
      calc
        (128:ℝ) = A/4*(512/A) := by field_simp; ring
        _ ≤ _ := by gcongr
    have hc := chip_gauss hn w v z hotCone coldCone (a:=A/s^2) (by positivity) hR hd
    refine mul_le_mul (hb s hs) (le_trans ?_ hc) (by positivity) (hp s hpos)
    have hr₀ : 0 ≤ radius A (testShift A) := (exp_pos _).le
    gcongr
  rw [← hI.2]
  refine le_trans ?_ (setIntegral_mono_set hI.1 hnn (Eventually.of_forall hsub))
  have z₀ := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hI.1.mono_set hsub) measurableSet_Ioc hfloor
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at z₀
  norm_num at z₀
  exact z₀

theorem thermal_minorant {b n : ℝ} (hb : 0 < b) (hn : 1 ≤ n) {s : ℝ}
    (hs : s ∈ Ioc (1:ℝ) 2) : exp (-4-b^2)/2 ≤ Heat.weight (b/n) s := by
  have hs₁ := hs.1
  have hs₂ := hs.2
  have hp : 0 < n := by linarith
  have hp' : 0 < s := by linarith
  have h : b/n/s ≤ b := (div_le_self (by positivity) hs₁.le).trans (div_le_self hb.le hn)
  unfold Heat.weight
  apply div_le_div₀ (by positivity) _ hp' hs₂
  exact Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (by positivity) h 2])

theorem thermal_lower {n} (hn : 64 ≤ n)
    (w v : Fin (n/32) → Grid n → ℝ) (z : Grid n → ℝ)
    (hotCone : ∀ j, Cone j.val (w j)) (coldCone : ∀ j, Cone (n-1-j.val) (v j))
    {b A : ℝ} (hb : 0 < b) (ha : 0 < A) :
    exp (-4-b^2)/2 * ((n:ℝ)^3 * (radius A (testShift A))^2 / 8388608) /
      (b⁻¹ + log n + exp (-1)) ≤
      pairCost (mix (Heat.weight (b/n)) A time height) w v z / Heat.mass (b/n) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hz := Heat.normalization hb hn'.le
  have hlog := Real.log_pos hn'
  have hp : 0 < Heat.mass (b/n) := lt_of_lt_of_le (by positivity) hz.1
  have hρ := Heat.weight_int (show 0 < b/n by positivity)
  have h := mixture_lower hn w v z hotCone coldCone hρ (fun s hs => (Heat.wpos _ hs).le)
    (by positivity : 0 ≤ exp (-4-b^2)/2) (fun _ hs => thermal_minorant hb hn'.le hs) ha
  exact div_le_div₀ (le_trans (by positivity) h) h hp hz.2

end
end PhotonicMesh.Probe
