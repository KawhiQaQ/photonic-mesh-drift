import PhotonicMesh.TurnPaths
import PhotonicMesh.TurnBand

/-! The mixed difference of the vector-valued ray rewards as a signed
Gram energy. Neither endpoint command contributes to this difference. -/
namespace PhotonicMesh.Route
noncomputable section
open Finset PhotonicMesh.Probe
variable {k r c : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def delta (R : ℕ → ℕ → E) := R 0 0 - R 1 0 - R 0 1 + R 1 1

def ray (F : ℕ → ℕ → E) (c : ℕ) (z : Index k r) (u v : ℕ) :=
  (1/2:ℝ) • ∑ t : Fin (16*r), F t.val (slot (shi c z u) (shs z u v) t.val)

def pair (F : ℕ → ℕ → E) (c : ℕ) (z : Index k r) :
    Fin (16*r) ⊕ Fin (16*r) → E :=
  Sum.elim (fun t => F t.val (slot (base c z) (turn z) t.val + 2*r))
    (fun t => F t.val (slot (base c z) (turn z) t.val + 2*min r (Nat.dist t.val (turn z))))

lemma start_big (c : ℕ) (z : Index k r) : 128*r ≤ base c z := by
  unfold base
  have := Nat.le_mul_of_pos_right (128*r) (show 0 < z.1.val+1 by omega)
  omega

omit [InnerProductSpace ℝ E] in
lemma slice (F : ℕ → E) {i s t : ℕ} (hi : 128*r ≤ i) (hs : r ≤ s) (ht : t < 16*r) :
    F (slot i s t) - F (slot (i+2*r) (s-r) t) - F (slot i (s+r) t) +
    F (slot (i+2*r) s t) =
    F (slot i s t + 2*r) - F (slot i s t + 2*min r (Nat.dist t s)) := by
  rw [show slot (i+2*r) s t = slot i s t + 2*r by unfold slot; omega]
  by_cases he : t ≤ s
  · rw [show slot i (s+r) t = slot i s t by unfold slot; omega,
        show slot (i+2*r) (s-r) t = slot i s t + 2*min r (Nat.dist t s) by
          unfold slot Nat.dist; omega]
    abel
  · rw [show slot (i+2*r) (s-r) t = slot i s t by unfold slot; omega,
        show slot i (s+r) t = slot i s t + 2*min r (Nat.dist t s) by
          unfold slot Nat.dist; omega]
    abel

lemma combine (F : ℕ → ℕ → E) (c : ℕ) (z : Index k r) :
    delta (ray F c z) =
    (1/2:ℝ) • ∑ j, Turn.signed (16*r) j • pair F c z j := by
  simp only [delta,ray,shi,shs,mul_zero,mul_one,add_zero,tsub_zero,Nat.add_sub_cancel,
    ← smul_sub,← smul_add,← sum_sub_distrib,← sum_add_distrib]
  rw [Fintype.sum_sum_type]
  simp only [Turn.signed,pair,Sum.elim_inl,Sum.elim_inr,one_smul,neg_smul,
    sum_neg_distrib,← sub_eq_add_neg,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun t _ => slice _ (start_big c z) (by unfold turn; omega) t.isLt

lemma gram_energy {ι : Type*} [Fintype ι] (Z : ι → E) (w : ι → ℝ) :
    ‖(1/2:ℝ) • ∑ j, w j • Z j‖^2 =
    qform (fun i j => inner ℝ (Z i) (Z j)) w / 4 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,conj_trivial,qform]
  rw [show ((1/2:ℝ))^2 = 1/4 by norm_num,one_div,div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem energy (F : ℕ → ℕ → E) (c : ℕ) (z : Index k r) :
    ‖delta (ray F c z)‖^2 =
    qform (fun i j => inner ℝ (pair F c z i) (pair F c z j)) (Turn.signed (16*r)) / 4 := by
  rw [combine,gram_energy]

def error (F : ℕ → ℕ → E) (P Q : ℕ → E) (c : ℕ) (z : Index k r) (u v : ℕ) :=
  let path := rail (shi c z u) (shs z u v)
  ray F c z u v - (P (path 0) + Q (path (16*r)))

theorem cancel (F : ℕ → ℕ → E) (P Q : ℕ → E) (c : ℕ) (z : Index k r) :
    delta (error F P Q c z) = delta (ray F c z) := by
  have hh (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
      rail (shi c z u) (shs z u v) (16*r) = base c z+2*turn z+2*r*v+1-16*r := by
    have := z.2.2.isLt
    have hru : r*u ≤ r := by simpa using Nat.mul_le_mul_left r hu
    have hrv : r*v ≤ r := by simpa using Nat.mul_le_mul_left r hv
    unfold rail shi shs turn
    rw [mul_assoc 2 r u,mul_assoc 2 r v]
    split <;> omega
  simp only [delta,error,hh 0 0 (by decide) (by decide),hh 1 0 (by decide) (by decide),
    hh 0 1 (by decide) (by decide),hh 1 1 (by decide) (by decide),
    show ∀ i s, rail i s 0 = i by simp [rail]]
  abel

omit [InnerProductSpace ℝ E] in
lemma rectangle (R : ℕ → ℕ → E) :
    ‖delta R‖^2 ≤ 4*(‖R 0 0‖^2 + ‖R 1 0‖^2 + ‖R 0 1‖^2 + ‖R 1 1‖^2) := by
  have hc (x y : E) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith [sq_nonneg (‖x‖-‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2]
  rw [show delta R = (R 0 0-R 1 0)-(R 0 1-R 1 1) by unfold delta; abel]
  linarith [hc (R 0 0-R 1 0) (R 0 1-R 1 1),hc (R 0 0) (R 1 0),hc (R 0 1) (R 1 1)]

end
end PhotonicMesh.Route
