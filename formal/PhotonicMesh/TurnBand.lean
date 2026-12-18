import PhotonicMesh.OneTurn
import PhotonicMesh.MeshScaling

/-! The complete signed tent and the covariance band at scale h/N.
Coordinates are measured in units of N pitches. -/
namespace PhotonicMesh.Turn
noncomputable section
open Real Finset MeasureTheory PhotonicMesh.Probe

variable {h : ℕ}

def dx (s : ℕ) (N : ℝ) (t : Fin h) := ((t.val:ℝ)-s)/N
def near (s : ℕ) (N L : ℝ) (t : Fin h) := L + (Nat.dist t.val s:ℝ)/N
def far (s r : ℕ) (N L : ℝ) (t : Fin h) :=
  near s N L t + 2*((r - Nat.dist t.val s : ℕ):ℝ)/N

def signed (h : ℕ) : Fin h ⊕ Fin h → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
def xx (h s : ℕ) (N : ℝ) : Fin h ⊕ Fin h → ℝ := Sum.elim (dx s N) (dx s N)
def yy (h s r : ℕ) (N L : ℝ) : Fin h ⊕ Fin h → ℝ :=
  Sum.elim (near s N L) (far s r N L)

lemma area {s r : ℕ} (hs : s+r ≤ h) {N : ℝ} (hN : 0 < N) (L : ℝ) :
    (r:ℝ)^2/N ≤ ∑ t : Fin h, (far s r N L t - near s N L t) := by
  let pick (j : Fin r) : Fin h := ⟨s+j.val, by omega⟩
  have hp : Function.Injective pick := by
    intro i j h'
    have := congrArg Fin.val h'
    dsimp [pick] at this
    exact Fin.ext (by omega)
  have hh : (r:ℝ)^2 ≤ ∑ j : Fin r, 2*((r:ℝ)-j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2*((r:ℝ)-j))]
    exact half_tent r
  refine (div_le_div_of_nonneg_right hh hN.le).trans ?_
  rw [sum_div]
  let f (t : Fin h) := far s r N L t - near s N L t
  have hnn (t : Fin h) : 0 ≤ f t := by unfold f far; rw [add_sub_cancel_left]; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ (univ.image pick)) (fun i _ _ => hnn i))
  rw [sum_image hp.injOn]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro j _
  unfold f far
  rw [add_sub_cancel_left,show Nat.dist (pick j).val s = j.val by
    unfold pick Nat.dist; dsimp; omega, Nat.cast_sub j.isLt.le]

def floorPower (r : ℕ) (N L A : ℝ) :=
  (exp (-5*A) * (A/(2*L)) * ((r:ℝ)^2/N))^2

theorem full_tent {s r : ℕ} (hs : s+r ≤ h) (hr : 2*r ≤ h)
    {N L A a : ℝ} (hN : 0 < N) (hL : 0 < L) (hsize : (h:ℝ)/N ≤ L)
    (hA : 0 < A) (lo : A/4 ≤ a*L^2) (hi : a*L^2 ≤ A) :
    floorPower r N L A ≤ qform (gauss a (xx h s N) (yy h s r N L)) (signed h) := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ a*L^2) (by positivity)
  refine le_trans ?_ (gauss_lower _ _ _ ha 0)
  unfold floorPower
  apply pow_le_pow_left₀ (by positivity)
  rw [Fintype.sum_sum_type]
  simp only [xx, yy, signed, Sum.elim_inl, Sum.elim_inr, witness, add_zero,
    one_mul, neg_one_mul, sum_neg_distrib, ← sub_eq_add_neg, ← sum_sub_distrib]
  have hh : exp (-5*A) * (A/(2*L)) ≤ exp (-5*a*L^2) * (2*a*L) := by
    apply mul_le_mul (exp_le_exp.mpr (by linarith)) _ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply (mul_le_mul hh (area hs hN L) (by positivity) (by positivity)).trans
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have ht := t.isLt
  have hdist : Nat.dist t.val s + 2*(r-Nat.dist t.val s) ≤ h := by unfold Nat.dist; omega
  have hcast : (Nat.dist t.val s:ℝ) + 2*((r-Nat.dist t.val s : ℕ):ℝ) ≤ h := by
    exact_mod_cast hdist
  apply increment ha hL
  · unfold near; exact le_add_of_nonneg_right (by positivity)
  · unfold far; exact le_add_of_nonneg_right (by positivity)
  · unfold far near
    rw [add_assoc,← add_div]
    linarith [div_le_div_of_nonneg_right hcast hN.le]
  · unfold dx
    rw [abs_div, abs_of_pos hN]
    apply le_trans (div_le_div_of_nonneg_right _ hN.le) hsize
    rw [abs_le]
    have ht' : (t.val:ℝ) ≤ h := by exact_mod_cast ht.le
    have hs' : (s:ℝ) ≤ h := by exact_mod_cast (show s ≤ h by omega)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) t.val,Nat.cast_nonneg (α:=ℝ) s]

theorem band {s r : ℕ} (hs : s+r ≤ h) (hr : 2*r ≤ h)
    {N L A q : ℝ} (hN : 0 < N) (hL : 0 < L) (hsize : (h:ℝ)/N ≤ L) (hA : 0 < A)
    {ρ : ℝ → ℝ} (hi : IntegrableOn ρ (Set.Ioi 0)) (hp : ∀ t > 0, 0 ≤ ρ t)
    (hb : ∀ t ∈ Set.Ioc L (2*L), q ≤ ρ t) :
    L*q*floorPower r N L A ≤
      qform (mix ρ A (xx h s N) (yy h s r N L)) (signed h) := by
  let F (t : ℝ) := ρ t * qform (gauss (A/t^2) (xx h s N) (yy h s r N L)) (signed h)
  have hI := q_integral hi hA.le (xx h s N) (yy h s r N L) (signed h)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hp t ht) (gauss_nonnegative _ _ (by positivity) _)
  have hsub : Set.Ioc L (2*L) ⊆ Set.Ioi (0:ℝ) := fun _ ht => hL.trans ht.1
  have hf (t : ℝ) (ht : t ∈ Set.Ioc L (2*L)) : q*floorPower r N L A ≤ F t := by
    have ht' := hL.trans ht.1
    refine mul_le_mul (hb t ht) (full_tent hs hr hN hL hsize hA ?_ ?_)
      (sq_nonneg _) (hp t ht')
    · field_simp
      nlinarith [ht.2]
    · field_simp
      nlinarith [ht.1]
  rw [← hI.2]
  refine le_trans ?_ (setIntegral_mono_set hI.1 hnn (Filter.Eventually.of_forall hsub))
  have h₀ := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hI.1.mono_set hsub) measurableSet_Ioc hf
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, show 2*L-L=L by ring,← mul_assoc] at h₀
  exact h₀



theorem exponential_tent {s r : ℕ} (hs : s+r ≤ h) (hr : 2*r ≤ h)
    {N L c : ℝ} (hN : 0 < N) (hL : 0 < L) (hsize : (h:ℝ)/N ≤ L)
    (hmax : L ≤ 1) (hc : 0 < c) :
    L * exp (-4) * floorPower r N L (c^2) ≤ gaussianMass *
      qform (laplace c (xx h s N) (yy h s r N L)) (signed h) := by
  have hi : IntegrableOn (fun t : ℝ => exp (-t^2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) (by norm_num)).integrableOn (s:=Set.Ioi 0)
  have hh : ∀ t ∈ Set.Ioc L (2*L), exp (-4) ≤ exp (-t^2) := by
    intro t ht
    apply exp_le_exp.mpr
    nlinarith [ht.1, ht.2]
  refine (band hs hr hN hL hsize (sq_pos_of_pos hc) hi (fun _ _ => (exp_pos _).le) hh).trans ?_
  apply le_of_eq
  simp only [qform,laplace_mixture hc,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem thermal_tent {s r : ℕ} (hs : s+r ≤ h) (hr : 2*r ≤ h)
    {N L A b : ℝ} (hN : 0 < N) (hL : 0 < L) (hsize : (h:ℝ)/N ≤ L)
    (hmax : L ≤ 1) (hmin : 1 ≤ N*L) (hb : 0 < b) (hA : 0 < A) :
    exp (-4-b^2)/2 * floorPower r N L A ≤
      qform (mix (Heat.weight (b/N)) A (xx h s N) (yy h s r N L)) (signed h) := by
  have hh : ∀ t ∈ Set.Ioc L (2*L), exp (-4-b^2)/(2*L) ≤ Heat.weight (b/N) t := by
    intro t ht
    have ht' := hL.trans ht.1
    have h1 : b/N/t ≤ b := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have hnt := mul_le_mul_of_nonneg_left ht.1.le hN.le
      exact le_mul_of_one_le_right hb.le (by linarith)
    unfold Heat.weight
    refine (div_le_div_of_nonneg_left (exp_pos _).le ht' ht.2).trans
      (div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) ht'.le)
    nlinarith [ht.2, pow_le_pow_left₀ (by positivity) h1 2]
  have hi := Heat.weight_int (show 0 < b/N by positivity)
  have h₀ := band hs hr hN hL hsize hA hi (fun _ ht => (Heat.wpos _ ht).le) hh
  rw [show L * (exp (-4-b^2)/(2*L)) = exp (-4-b^2)/2 by field_simp] at h₀
  exact h₀

end
end PhotonicMesh.Turn
