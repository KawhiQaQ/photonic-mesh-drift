import PhotonicMesh.ColumnBound

/-! Two-sided estimates on one centered Gram. Coordinates consist of the two
families of diagonals used in the cone test and all remaining real components
of the tangent. No average over the ideal unitary is required. -/
namespace PhotonicMesh.Probe
noncomputable section
open Finset MeasureTheory Real

variable {n : ℕ} {ι : Type*} [Fintype ι]

structure Frame (n : ℕ) (ι : Type*) [Fintype ι] where
  w : Fin (n/32) → Grid n → ℝ
  v : Fin (n/32) → Grid n → ℝ
  z : Grid n → ℝ
  rest : ι → Grid n → ℝ
  hot : ∀ j, Cone j.val (w j)
  cold : ∀ j, Cone (n-1-j.val) (v j)
  G : Grid n → Grid n → ℝ
  T : Grid n → Grid n → ℝ
  valid : OpticalGram G T
  coordinates : ∀ a b, G a b - T a b =
    (∑ j, ((w j-z) a * (w j-z) b + (v j-z) a * (v j-z) b)) +
    ∑ i, rest i a * rest i b

private lemma flipSum {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → ℝ) :
    ∑ x, ∑ y, ∑ i, f x y i = ∑ i, ∑ x, ∑ y, f x y i := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma frame_identity (F : Frame n ι) (K : Grid n → Grid n → ℝ) :
    response F.G F.T K = pairCost K F.w F.v F.z + ∑ i, qform K (F.rest i) := by
  unfold response
  simp_rw [F.coordinates, add_mul, sum_mul]
  simp only [add_mul, sum_add_distrib]
  unfold pairCost qform
  rw [sum_add_distrib (s:=univ) (f:=fun j => ∑ i, ∑ k, (F.w j-F.z) i * (F.w j-F.z) k * K i k)]
  exact congrArg₂ (·+·) (congrArg₂ (·+·)
    (flipSum fun x y i => (F.w i - F.z) x * (F.w i - F.z) y * K x y)
    (flipSum fun x y i => (F.v i - F.z) x * (F.v i - F.z) y * K x y))
    (flipSum fun x y i => F.rest i x * F.rest i y * K x y)

lemma pair_le (F : Frame n ι) {K : Grid n → Grid n → ℝ} (hK : nonnegative K) :
    pairCost K F.w F.v F.z ≤ response F.G F.T K := by
  rw [frame_identity]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hK _)

lemma mix_nn {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Set.Ioi 0))
    (hp : ∀ s > 0, 0 ≤ ρ s) {A : ℝ} (ha : 0 ≤ A) (x y : ι → ℝ) :
    nonnegative (mix ρ A x y) := by
  intro w
  rw [← (q_integral hi ha x y w).2]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (hp s hs) (gauss_nonnegative x y (by positivity) w)

lemma laplace_nn (x y : ι → ℝ) {c : ℝ} (hc : 0 < c) : nonnegative (laplace c x y) := by
  have hi : IntegrableOn (fun s : ℝ => exp (-s^2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) (by norm_num)).integrableOn (s:=Set.Ioi 0)
  intro w
  have hh := mix_nn hi (fun _ _ => (exp_pos _).le) (sq_nonneg c) x y w
  have eq : qform (mix (fun s => exp (-s^2)) (c^2) x y) w =
      gaussianMass * qform (laplace c x y) w := by
    simp only [qform, laplace_mixture hc, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq] at hh
  exact nonneg_of_mul_nonneg_right hh (by unfold gaussianMass; positivity)

theorem gaussian_bounds (hn : 64 ≤ n) (F : Frame n ι) {a : ℝ} (ha : 0 < a) :
    (n:ℝ)^3 * (radius a (testShift a))^2 / 8388608 ≤
      response F.G F.T (gauss a time height) ∧
    response F.G F.T (gauss a time height) ≤ (n:ℝ)^3/2 := by
  have hd : 128 ≤ a * (testShift a/2-1) := by unfold testShift; field_simp; linarith
  constructor
  · exact (chip_gauss hn F.w F.v F.z F.hot F.cold ha.le
      (by unfold testShift; positivity) hd).trans (pair_le F (gauss_nonnegative _ _ ha.le))
  · exact bounded_kernel F.valid _ (fun _ _ => (exp_pos _).le)
      (fun _ _ => exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity)))

theorem exponential_bounds (hn : 64 ≤ n) (F : Frame n ι) {c : ℝ} (hc : 0 < c) :
    exp (-4) * ((n:ℝ)^3 * (radius (c^2) (testShift (c^2)))^2 / 8388608) / gaussianMass ≤
      response F.G F.T (laplace c time height) ∧
    response F.G F.T (laplace c time height) ≤ (n:ℝ)^3/2 := by
  constructor
  · exact (exponential_lower hn F.w F.v F.z F.hot F.cold hc).trans
      (pair_le F (laplace_nn _ _ hc))
  · apply bounded_kernel F.valid _ (fun _ _ => (exp_pos _).le)
    intro i j
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

theorem thermal_bounds (hn : 64 ≤ n) (F : Frame n ι) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    let E := response F.G F.T (mix (Heat.weight (b/n)) (c^2) time height) / Heat.mass (b/n)
    exp (-4-b^2)/2 * ((n:ℝ)^3 * (radius (c^2) (testShift (c^2)))^2 / 8388608) /
      (b⁻¹ + log n + exp (-1)) ≤ E ∧
    E ≤ (n:ℝ)^3 * (b⁻¹ + 2 + 2*(c⁻¹ + exp (-1) + 1)) /
      (2 * (exp (-1-b^2)*log n)) := by
  have hi := Heat.weight_int (show 0 < b/n by positivity)
  refine ⟨?_, thermal_upper (by omega) F.valid hb hc⟩
  exact (thermal_lower hn F.w F.v F.z F.hot F.cold hb (sq_pos_of_pos hc)).trans
    (div_le_div_of_nonneg_right (pair_le F (mix_nn hi
      (fun _ hs => (Heat.wpos _ hs).le) (sq_nonneg c) _ _)) (mass_nn _))

end
end PhotonicMesh.Probe
