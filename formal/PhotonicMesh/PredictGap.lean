import PhotonicMesh.LagEnergy
import PhotonicMesh.BarEvents

/-! One finite gap, oriented either forwards or backwards. μ has mass N.
G is the filled ray minus the deterministic all-cross ray and M the
added bypass field. The predictor is implemented at one endpoint. -/
namespace PhotonicMesh.Predict
open Finset Real PhotonicMesh.Bridge
noncomputable section
variable {n d a b w : ℕ} {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : ℝ}

structure Coupling (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (n a b : ℕ) (D : ℝ) where
  μ : Ω → ℝ
  X : Ω → ℕ
  B : ℕ → ℕ → Finset Ω
  law : Rays n a b μ X B
  w : ℕ
  defect : w ≤ b-a
  upper : ℕ → Ω → ℕ
  lower : ℕ → Ω → ℕ
  top : Wall w μ upper
  bot : Wall w μ lower
  M : Ω → E
  miss : ∀ x, ‖M x‖ ≤ total w upper x + total w lower x
  G : Ω → Fin (b-a) → E
  cov : ∀ x, envelope (G x) D
  cross : ∀ x, (∀ t ∈ Ico a b, ∀ p < n, x ∉ B t p) → ∀ j, G x j = 0

def Coupling.risk (v : Coupling E Ω n a b D) :=
  avg v.μ (fun x => ‖(1/2:ℝ) • ((∑ j, v.G x j) - v.M x)‖^2)

lemma bypass {μ : Ω → ℝ} {X : ℕ → Ω → ℕ} (hw : Wall w μ X)
    (hs : w ≤ b-a) (hd : b-a ≤ d) :
    avg μ (fun x => (total w X x)^2) ≤ 3*(↑(b-a:ℕ):ℝ)*log (d+1) := by
  refine (raw_bounds hw).2.trans ?_
  by_cases hz : w = 0
  · rw [hz,Nat.cast_zero,zero_add,log_one,mul_zero]
    exact mul_nonneg (by positivity) (log_nonneg (by simp))
  have hu : 2*(w:ℝ)+1 ≤ 3*(↑(b-a:ℕ):ℝ) := by exact_mod_cast (by omega : 2*w+1 ≤ 3*(b-a))
  have hi : (w:ℝ)+1 ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : w+1 ≤ d+1)
  exact mul_le_mul hu (log_le_log (by positivity) hi) (log_nonneg (by simp)) (by positivity)

lemma split_charge (s u : E) (x y : ℝ) (hm : ‖u‖ ≤ x+y) :
    ‖(1/2:ℝ) • (s-u)‖^2 ≤ ‖s‖^2 + x^2 + y^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have hu := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le s u) 2
  nlinarith [sq_nonneg (‖s‖-‖u‖),sq_nonneg ‖s‖,sq_nonneg (x-y)]

def tariff (n d t : ℕ) (D : ℝ) := 6*log (d+1) + 6*D*(d:ℝ)^2*bill n d t

theorem gap (v : Coupling E Ω n a b D) (hD : 0 ≤ D) (hd : 0 < d) (hs : b-a ≤ d) :
    v.risk ≤ ∑ t ∈ Ico a b, tariff n d t D := by
  classical
  let Z x := ∑ j, v.G x j
  let T := univ.filter (fun x => Z x ≠ 0)
  have ht : turns v.B n a b T := by
    intro x hx
    by_contra! h
    apply (mem_filter.mp hx).2
    exact sum_eq_zero (fun j _ => v.cross x h j)
  have hm := bad_charge v.law ht hd hs
  have hf : avg v.μ (fun x => ‖Z x‖^2) ≤ 6*D*(d:ℝ)^2*amount n d a b := by
    unfold avg
    rw [← sum_subset (subset_univ T) (by
      intro x _ hx
      have he : Z x = 0 := by by_contra hh;exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
      simp [he])]
    refine le_trans (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (lag_bound hD (v.cov x)) (v.law.pos x)) ?_
    rw [← sum_mul]
    unfold mass at hm
    linarith [mul_le_mul_of_nonneg_left hm hD]
  have hu := bypass v.top v.defect hs
  have hl := bypass v.bot v.defect hs
  have hb := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
    (split_charge (Z x) (v.M x) _ _ (v.miss x)) (v.law.pos x))
  unfold Coupling.risk
  unfold avg at *
  simp only [mul_add,sum_add_distrib] at hb
  simp only [tariff,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,← Finset.mul_sum]
  unfold amount at hf
  unfold Z at *
  linarith

theorem total_rate (n d : ℕ) (hD : 0 ≤ D) (hd : 0 < d) :
    ∑ t ∈ range n, tariff n d t D ≤
      6*n*log (d+1) + 6*D*(d:ℝ)^2*n*(8+16*A n d) := by
  simp only [tariff,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (bill_sum n d hd) (show 0 ≤ 6*D*(d:ℝ)^2 by positivity)]

end
end PhotonicMesh.Predict
