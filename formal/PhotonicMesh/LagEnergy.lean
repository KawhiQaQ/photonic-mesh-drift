import PhotonicMesh.ColumnBound
import PhotonicMesh.ThermalIncrement

/-! Time-lag summation of the filled ray difference, including the
logarithmic thermal singularity. No spatial independence assumption. -/
namespace PhotonicMesh.Predict
open Finset Real PhotonicMesh.Probe PhotonicMesh.Heat
noncomputable section
variable {h : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lag (h j : ℕ) : ℝ := 1 + max 0 (log h - log ((j:ℝ)+1))

lemma lag_one (h j : ℕ) : 1 ≤ lag h j := le_add_of_nonneg_right (le_max_left ..)

lemma row (i : Fin h) : ∑ j : Fin h, lag h (Nat.dist i.val j.val) ≤ 6*h := by
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast (by have := i.isLt;omega : 1 ≤ h)
  refine (radial_sum i (lag h) (fun j => by linarith [lag_one h j])).trans ?_
  have hle : ∑ j ∈ range h, lag h (j+1) ≤ ∑ j ∈ range h, (1+(log h - log ((j:ℝ)+1))) := by
    refine sum_le_sum fun j hj => add_le_add le_rfl (max_le ?_ ?_)
    · exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast mem_range.mp hj))
    · push_cast
      exact sub_le_sub_left (log_le_log (by positivity) (by linarith)) _
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hle
  have hp : lag h 0 ≤ 2*h := by
    simp only [lag,Nat.cast_zero,zero_add,log_one,sub_zero,max_eq_right (log_nonneg hh)]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < (h:ℝ))]
  linarith [log_sum h]

def envelope (G : Fin h → E) (D : ℝ) :=
  ∀ i j, inner ℝ (G i) (G j) ≤ D*lag h (Nat.dist i.val j.val)

theorem lag_bound {G : Fin h → E} {D : ℝ} (hd : 0 ≤ D) (he : envelope G D) :
    ‖∑ t, G t‖^2 ≤ 6*D*(h:ℝ)^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine le_trans (b:=∑ _i : Fin h, D*(6*h)) (sum_le_sum ?_) ?_
  · intro i _
    rw [inner_sum]
    refine (sum_le_sum (fun j _ => he i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) hd
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem smooth {G : Fin h → E} {D : ℝ} (hd : 0 ≤ D)
    (hg : ∀ i, ‖G i‖^2 ≤ D) : envelope G D := by
  intro i j
  have hh := sq_nonneg ‖G i - G j‖
  rw [norm_sub_sq_real] at hh
  exact le_trans (by linarith [hg i,hg j] : inner ℝ (G i) (G j) ≤ D)
    (le_mul_of_one_le_right hd (lag_one ..))

theorem regular {v w : E} {t : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hc : inner ℝ v w = exp (-t)) : ‖v-w‖^2 ≤ 2*t := by
  rw [norm_sub_sq_real,hv,hw,hc]
  linarith [add_one_le_exp (-t)]

lemma heat_pair {j : ℕ} {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ C)
    (hd : log (y/x) ≤ C + log h - log ((j:ℝ)+1)) :
    Heat.mass x - Heat.mass y ≤ (4+C)*lag h j := by
  have hz := lag_one h j
  rcases le_total x y with hxy|hyx
  · have ht := (increment_bound hx hxy).2
    have hle : log h - log ((j:ℝ)+1) ≤ lag h j - 1 := by
      unfold lag; linarith [le_max_right (0:ℝ) (log h - log ((j:ℝ)+1))]
    nlinarith
  · nlinarith [(increment_bound hy hyx).1]

/-- Both filled rays use the same unit-variance field. R i j is the
positive radial argument including the pitch cutoff. -/
theorem heat {v w : Fin h → E} {C D : ℝ} (hc : 0 ≤ C) (hd : 0 < D)
    (R : Bool → Bool → Fin h → Fin h → ℝ) (hr : ∀ a b i j, 0 < R a b i j)
    (ratio : ∀ a b c d i j, log (R a b i j/R c d i j) ≤
      C + log h - log ((Nat.dist i.val j.val:ℝ)+1))
    (cov : ∀ a b i j, inner ℝ (if a then v i else w i) (if b then v j else w j) =
      Heat.mass (R a b i j)/D) : envelope (fun i => v i-w i) (2*(4+C)/D) := by
  intro i j
  have hh := fun a b c d => heat_pair (hr c d i j) (hr a b i j) hc (ratio a b c d i j)
  have h1 := cov true true i j
  have h2 := cov true false i j
  have h3 := cov false true i j
  have h4 := cov false false i j
  simp only [Bool.false_eq_true,↓reduceIte] at h1 h2 h3 h4
  rw [inner_sub_left,inner_sub_right,inner_sub_right,h1,h2,h3,h4]
  field_simp
  linarith [hh true false true true,hh false true false false]

end
end PhotonicMesh.Predict
