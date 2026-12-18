import PhotonicMesh.KernelMixtures

/-! Gaussian subordination on the half line by the changes of variable
s ↦ s − b/s and s ↦ b/s. -/
namespace PhotonicMesh.Probe
noncomputable section
open MeasureTheory Set Real

def gaussianMass : ℝ := √π / 2

lemma subordination {b : ℝ} (hb : 0 ≤ b) :
    (∫ s in Ioi (0:ℝ), exp (-s^2) * exp (-(b/s)^2)) = gaussianMass * exp (-2*b) := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa [gaussianMass] using integral_gaussian_Ioi 1
  let g := fun s : ℝ => exp (-s^2)
  let r := fun s : ℝ => b/s
  let t := fun s : ℝ => s-b/s
  let f := fun s => g (t s)
  have dr (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivWithinAt r (-(b/s^2)) (Ioi 0) s := by
    have h := (hasDerivAt_const s b).div (hasDerivAt_id' s) (mem_Ioi.mp hs).ne'
    simpa [r, neg_div] using! h.hasDerivWithinAt (s:=Ioi 0)
  have dt (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivWithinAt t (1+b/s^2) (Ioi 0) s := by
    simpa [sub_neg_eq_add, t, r] using!
      ((hasDerivAt_id' s).hasDerivWithinAt.sub (dr s hs))
  have hr : StrictAntiOn r (Ioi 0) := by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_left hb hx hxy
  have ht : StrictMonoOn t (Ioi 0) := by
    intro x hx y hy hxy
    exact sub_lt_sub hxy (hr hx hy hxy)
  have imr : r '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact div_pos hb hs
    · intro hx
      refine ⟨b/x, div_pos hb hx, ?_⟩
      unfold r
      field_simp [hb.ne', (mem_Ioi.mp hx).ne']
  have imt : t '' Ioi 0 = Set.univ := by
    ext y
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    let d := √(y^2+4*b)
    have hd : d^2 = y^2+4*b := Real.sq_sqrt (by positivity)
    have hd' : 0 ≤ d := Real.sqrt_nonneg _
    have h : 0 < (y+d)/2 := by nlinarith
    refine ⟨(y+d)/2, h, ?_⟩
    unfold t
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff h.ne']
    nlinarith
  have hgauss : IntegrableOn g (t '' Ioi 0) := by
    rw [imt]
    simpa [g] using (integrable_exp_neg_mul_sq (b:=1) (by norm_num)).integrableOn
      (s:=Set.univ)
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi dt ht.injOn g).mp hgauss
  have hf : IntegrableOn f (Ioi 0) := by
    refine hpull.mono' (Measurable.aestronglyMeasurable (by unfold f g t; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' := mem_Ioi.mp hs
    rw [Real.norm_of_nonneg (show 0 ≤ f s from (exp_pos _).le), smul_eq_mul,
      abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left (exp_pos _).le (by simp; positivity)
  have hrf := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi dr hr.injOn f).mp (by rw [imr]; exact hf)
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dt ht.injOn g
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dr hr.injOn f
  have giv : (∫ x, g x) = √π := by simpa [g] using integral_gaussian 1
  rw [imt, setIntegral_univ, giv] at h1
  rw [imr] at h2
  have h3 : √π = (∫ s in Ioi (0:ℝ), f s) + (∫ s in Ioi (0:ℝ), f s) := by
    rw [h1]
    nth_rw 1 [h2]
    rw [← integral_add hrf hf]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp := mem_Ioi.mp hs
    have eq : f (r s) = f s := by
      unfold f g t r
      rw [show b/(b/s) = s by field_simp, sub_sq_comm]
    dsimp only
    rw [eq, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
        smul_eq_mul, smul_eq_mul]
    change (1+b/s^2)*f s = _
    ring
  have h4 : gaussianMass = ∫ s in Ioi (0:ℝ), f s := by unfold gaussianMass; linarith
  rw [h4, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hp := mem_Ioi.mp hs
  unfold f g t
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

variable {ι : Type*}

def laplace (c : ℝ) (x y : ι → ℝ) (i j : ι) :=
  exp (-2*c*√((x i-x j)^2+(y i-y j)^2))

theorem laplace_mixture {c : ℝ} (hc : 0 < c) (x y : ι → ℝ) (i j : ι) :
    mix (fun s => exp (-s^2)) (c^2) x y i j = gaussianMass * laplace c x y i j := by
  let d := (x i-x j)^2+(y i-y j)^2
  have hd : 0 ≤ d := by unfold d; positivity
  have h := subordination (b:=c*√d) (by positivity)
  unfold laplace
  rw [mul_assoc (-2:ℝ)]
  refine Eq.trans ?_ h
  unfold mix gauss
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [div_pow, mul_pow, Real.sq_sqrt hd]
  change exp (-s^2) * exp (-(c^2/s^2)*d) = _
  rw [neg_mul, div_mul_eq_mul_div]


lemma scale_pairs {m : ℕ} [Fintype ι] (K : ι → ι → ℝ) (w v : Fin m → ι → ℝ)
    (z : ι → ℝ) (b : ℝ) :
    pairCost (fun i j => b*K i j) w v z = b * pairCost K w v z := by
  have eq (p : ι → ℝ) : qform (fun i j => b*K i j) p = b * qform K p := by
    simp only [qform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [pairCost, eq, Finset.mul_sum, mul_add]

theorem exponential_lower {n} (hn : 64 ≤ n)
    (w v : Fin (n/32) → Grid n → ℝ) (z : Grid n → ℝ)
    (hotCone : ∀ j, Cone j.val (w j)) (coldCone : ∀ j, Cone (n-1-j.val) (v j))
    {c : ℝ} (hc : 0 < c) :
    exp (-4) * ((n:ℝ)^3 * (radius (c^2) (testShift (c^2)))^2 / 8388608) / gaussianMass ≤
      pairCost (laplace c time height) w v z := by
  have hi : IntegrableOn (fun s : ℝ => exp (-s^2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) (by norm_num)).integrableOn (s:=Ioi 0)
  have hm : 0 < gaussianMass := by unfold gaussianMass; positivity
  rw [div_le_iff₀ hm, mul_comm _ gaussianMass, ← scale_pairs]
  have eq : (fun i j : Grid n => gaussianMass * laplace c time height i j) =
      mix (fun s => exp (-s^2)) (c^2) time height := by
    funext i j
    exact (laplace_mixture hc time height i j).symm
  rw [eq]
  refine mixture_lower hn w v z hotCone coldCone hi (fun _ _ => (exp_pos _).le)
      (exp_pos _).le ?_ (by positivity)
  intro s hs
  exact Real.exp_le_exp.mpr (by nlinarith [hs.1,hs.2])

/-- The integral used for the finite-mixture calculation equals the radial
screened kernel, including the microscopic cutoff. -/
theorem bessel_mixture (b A : ℝ) (hA : 0 ≤ A) (x y : ι → ℝ) (i j : ι) :
    mix (Heat.weight b) A x y i j =
      Heat.mass (√(b^2 + A*((x i-x j)^2+(y i-y j)^2))) := by
  unfold mix Heat.mass
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only [Heat.weight, gauss]
  rw [div_mul_eq_mul_div, ← Real.exp_add, div_pow, div_pow, Real.sq_sqrt (by positivity)]
  congr 2
  ring

end
end PhotonicMesh.Probe
