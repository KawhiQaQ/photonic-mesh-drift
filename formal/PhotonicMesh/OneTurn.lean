import PhotonicMesh.GaussianWitness
import PhotonicMesh.ScreenInnovation

/-! Four rays with one stay each. The gap below measures the cancellation
against arbitrary functions of the left and right endpoints of a segment. -/
namespace PhotonicMesh.Turn
open Finset Real
noncomputable section

/-- Twice the geometric height of the active gate for a path beginning at i,
making a single bar at s, with local time t (all indices zero-based). -/
def height2 (i s t : ℤ) := min (2*(i+t)+1) (2*(i+2*s-t)+1)
def lastRail (i s h : ℤ) := i+2*s-h+1

theorem corners (i s h r : ℤ) :
    lastRail (i+2*r) (s-r) h = lastRail i s h ∧
    lastRail i (s+r) h = lastRail i s h + 2*r ∧
    lastRail (i+2*r) s h = lastRail i s h + 2*r := by
  unfold lastRail
  constructor
  · ring
  constructor <;> ring

/-- The difference is a sum of oriented field increments, even for an arbitrary
non-smooth field. The support and the triangular shape follow from the geometry. -/
theorem tent (F : ℤ → ℝ) (i s t r : ℤ) (hr : 0 ≤ r) :
    F (height2 i s t) - F (height2 (i+2*r) (s-r) t) - F (height2 i (s+r) t) +
      F (height2 (i+2*r) s t) =
    F (height2 i s t + 4*r) - F (height2 i s t + 4*min r |t-s|) := by
  have hh : height2 (i+2*r) s t = height2 i s t + 4*r := by unfold height2; omega
  rw [hh]
  by_cases ht : t ≤ s
  · have h₁ : height2 i (s+r) t = height2 i s t := by unfold height2; omega
    have h₂ : height2 (i+2*r) (s-r) t = height2 i s t + 4*min r |t-s| := by
      rw [abs_of_nonpos (by omega : t-s ≤ 0)]
      unfold height2; omega
    rw [h₁, h₂]; ring
  · have h₁ : height2 (i+2*r) (s-r) t = height2 i s t := by unfold height2; omega
    have h₂ : height2 i (s+r) t = height2 i s t + 4*min r |t-s| := by
      rw [abs_of_nonneg (by omega : 0 ≤ t-s)]
      unfold height2; omega
    rw [h₁, h₂]; ring

/-- Uniform derivative bound using the Gaussian probe. Distances u and v
are measured vertically from the probe, x is the time offset. -/
lemma increment {a L x u v : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (hu : L ≤ u) (huv : u ≤ v) (hv : v ≤ 2*L) (hx : |x| ≤ L) :
    exp (-5*a*L^2) * (2*a*L) * (v-u) ≤
    exp (-a*(x^2+u^2)) - exp (-a*(x^2+v^2)) := by
  have hl : exp (-5*a*L^2) ≤ exp (-a*(x^2+v^2)) := by
    apply Real.exp_le_exp.mpr
    have hxx := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hxx
    have hh : x^2 + v^2 ≤ 5*L^2 := by
      nlinarith [pow_le_pow_left₀ (by linarith) hv 2]
    nlinarith [mul_le_mul_of_nonneg_left hh ha]
  have hd : 2*a*L*(v-u) ≤ a*(v^2-u^2) := by
    have he : 2*L*(v-u) ≤ v^2-u^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he ha]
  have ee : exp (-a*(x^2+u^2)) = exp (-a*(x^2+v^2)) * exp (a*(v^2-u^2)) := by
    rw [← exp_add]; congr 1; ring
  rw [ee, mul_assoc]
  have hn : 0 ≤ 2*a*L*(v-u) := by have := sub_nonneg.mpr huv; positivity
  have hw : 2*a*L*(v-u) ≤ exp (a*(v^2-u^2))-1 := by linarith [add_one_le_exp (a*(v^2-u^2))]
  exact (mul_le_mul hl hw hn (exp_pos _).le).trans (by rw [mul_sub, mul_one])

/-- The times 0,...,r-1 on the two sides of a one-turn rectangle suffice
for a response proportional to r², even before using the rest of the tent. -/
lemma half_tent (r : ℕ) :
    (r:ℝ)^2 ≤ ∑ j ∈ range r, 2*((r:ℝ)-j) := by
  have hsum : (∑ j ∈ range r, (j:ℝ)) = (r:ℝ)*((r:ℝ)-1)/2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum]
  linarith [Nat.cast_nonneg (α:=ℝ) r]

/-- Turning-rectangle Gaussian energy, without an abstract RKHS assumption.
Positive weights sample the near side, negative weights the far side. -/
theorem gaussian_rectangle (r : ℕ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (x u v : Fin r → ℝ) (hu : ∀ j, L ≤ u j) (hv : ∀ j, v j ≤ 2*L)
    (hx : ∀ j, |x j| ≤ L) (gap : ∀ j, 2*((r:ℝ)-j.val) ≤ v j-u j) :
    let X : Fin r ⊕ Fin r → ℝ := Sum.elim x x
    let Y : Fin r ⊕ Fin r → ℝ := Sum.elim u v
    let signs : Fin r ⊕ Fin r → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
    (exp (-5*a*L^2) * (2*a*L) * (r:ℝ)^2)^2 ≤
      Probe.qform (Probe.gauss a X Y) signs := by
  intro X Y signs
  refine le_trans ?_ (Probe.gauss_lower X Y signs ha 0)
  apply pow_le_pow_left₀ (by positivity)
  rw [Fintype.sum_sum_type]
  simp only [X, Y, signs, Sum.elim_inl, Sum.elim_inr, Probe.witness, add_zero,
    one_mul, neg_one_mul, sum_neg_distrib, ← sub_eq_add_neg, ← sum_sub_distrib]
  have hs : (r:ℝ)^2 ≤ ∑ j : Fin r, 2*((r:ℝ)-j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2*((r:ℝ)-j))]
    exact half_tent r
  apply (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ exp (-5*a*L^2) * (2*a*L))).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hj : (j.val:ℝ) ≤ r := by exact_mod_cast j.isLt.le
  exact (mul_le_mul_of_nonneg_left (gap j) (by positivity :
    0 ≤ exp (-5*a*L^2) * (2*a*L))).trans
      (increment ha hL (hu j) (by linarith [gap j]) (hv j) (hx j))

end
end PhotonicMesh.Turn
