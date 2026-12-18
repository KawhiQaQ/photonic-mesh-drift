import PhotonicMesh.RaySpace
import PhotonicMesh.Accounting

/-! Projection of accumulated rail rewards onto the next cut. The exact
quadratic loss telescopes without postulating conditional variance laws. -/
noncomputable section
open Finset
namespace PhotonicMesh.Rays
variable {I : Type} [Fintype I] {T : ℕ} {C : Chain I}
def push (C : Chain I) (t : ℕ) (v : I → ℝ) (j : I) := ∑ i, v i * C.K t i j
def means (C : Chain I) (r : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0 => 0
  | t+1 => push C t (means C r t + r t)

def pathSum (L : Law C T) (r : ℕ → I → ℝ) (a : ℕ) := ∑ t ∈ range a, command L t (r t)
def energy (f : I → ℝ) := ∑ i, (f i)^2
def leak (C : Chain I) (r : ℕ → I → ℝ) (t : ℕ) :=
  energy (means C r t + r t) - energy (means C r (t+1))

lemma push_dual (t : ℕ) (u f : I → ℝ) :
    ∑ i, u i * step C t f i = ∑ j, push C t u j * f j := by
  simp only [step,push,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem prefix_overlap (L : Law C T) (r : ℕ → I → ℝ) (a b : ℕ)
    (ha : a ≤ b) (hb : b ≤ T) (f : I → ℝ) :
    inner ℝ (pathSum L r a) (command L b f) =
      ∑ i, means C r a i * walk C a b f i := by
  induction a with
  | zero => simp [pathSum,means]
  | succ a ih =>
    rw [pathSum,sum_range_succ,inner_add_left,← pathSum,ih (by omega),moments L (by omega),
      min_eq_left (show a ≤ T by omega),min_eq_left hb,← sum_add_distrib]
    simp_rw [← add_mul]
    rw [compose C (Nat.le_succ a) ha,next C le_rfl,same,means,← push_dual]
    rfl

lemma command_norm (L : Law C T) (t : ℕ) (f : I → ℝ) :
    ‖command L t f‖^2 = energy f := by
  rw [← real_inner_self_eq_norm_sq,moments L le_rfl,same]
  simp [energy,sq]

theorem path_balance (L : Law C T) (r : ℕ → I → ℝ) (a : ℕ) (ha : a ≤ T) (f : I → ℝ) :
    ‖pathSum L r a + command L a f‖^2 =
    (∑ t ∈ range a, leak C r t) + energy (means C r a + f) := by
  have step' (b : ℕ) (hb : b ≤ T) (g : I → ℝ) :
      ‖pathSum L r b + command L b g‖^2 =
      ‖pathSum L r b‖^2 + energy (means C r b + g) - energy (means C r b) := by
    rw [norm_add_sq_real,command_norm,prefix_overlap L r b b le_rfl hb,same]
    have e : energy (means C r b + g) = energy (means C r b) + energy g +
        2 * ∑ i, means C r b i * g i := by
      simp only [energy,mul_sum,← sum_add_distrib,Pi.add_apply]
      exact sum_congr rfl fun _ _ => by ring
    rw [e];ring
  rw [step' a ha]
  suffices ‖pathSum L r a‖^2 = (∑ t ∈ range a, leak C r t) + energy (means C r a) by
    rw [this]; ring
  induction a with
  | zero => simp [energy,pathSum,means]
  | succ a ih =>
    rw [pathSum,sum_range_succ,← pathSum,step' a (by omega),ih (by omega),
      sum_range_succ,leak]; ring
end PhotonicMesh.Rays
