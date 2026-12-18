import Mathlib

/-! Return-count moments on a wall-to-wall bridge. The discrete return sequence
is supplied by BoundaryTransport.wall_return. Index d is in defect spacings. -/
namespace PhotonicMesh.Bridge
open Finset
noncomputable section

def p (j : ℕ) : ℝ := 1/(2*(j:ℝ)+1)
def U (n : ℕ) := ∑ j ∈ range (n+1), p j
def C₂ (n : ℕ) := ∑ j ∈ range (n+1), p j * p (n-j)
def C₃ (n : ℕ) := ∑ j ∈ range (n+1), C₂ j * p (n-j)
def cum (n : ℕ) := ∑ j ∈ range (n+1), C₂ j

def visits (n : ℕ) := C₂ n / p n
def visitVariance (n : ℕ) := 2*C₃ n / p n - visits n - (visits n)^2

lemma pp (n : ℕ) : 0 < p n := by unfold p; positivity
lemma Up (n : ℕ) : 0 ≤ U n := sum_nonneg fun i _ => (pp i).le
lemma Us (n : ℕ) : U (n+1) = U n + p (n+1) := sum_range_succ _ _

theorem double (n : ℕ) : C₂ n = U n / ((n:ℝ)+1) := by
  have h : C₂ n * ((n:ℝ)+1) = (U n + U n)/2 := by
    unfold C₂ U
    have hr : ∑ j ∈ range (n+1), p (n-j) = ∑ j ∈ range (n+1), p j := by
      simpa using sum_range_reflect p (n+1)
    nth_rw 2 [← hr]
    rw [← sum_add_distrib, sum_div, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa using mem_range.mp hj
    unfold p
    have hx : 0 < 2*(((n-j : ℕ):ℝ))+1 := by positivity
    field_simp
    rw [Nat.cast_sub hj']
    ring
  rw [eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)]
  linarith

lemma cum_conv (n : ℕ) : ∑ j ∈ range (n+1), U j * p (n-j) = cum n := by
  induction n with
  | zero => simp [U, cum, C₂]
  | succ n ih =>
    rw [sum_range_succ']
    have he : ∀ j, U (j+1) * p (n+1-(j+1)) =
        U j * p (n-j) + p (j+1)*p (n+1-(j+1)) := by
      intro j
      rw [Us, add_mul, Nat.add_sub_add_right]
    simp_rw [he]
    rw [sum_add_distrib, ih, show U 0 = p 0 by simp [U]]
    unfold cum
    rw [sum_range_succ C₂ (n+1)]
    have h' : C₂ (n+1) = _ := sum_range_succ' (fun j => p j * p (n+1-j)) (n+1)
    rw [h']
    ring

theorem triple (n : ℕ) : (2*(n:ℝ)+3)*C₃ n = 3*cum n := by
  have eq : (2*(n:ℝ)+3)*C₃ n =
      ∑ j ∈ range (n+1), (C₂ j + 2*(U j * p (n-j))) := by
    unfold C₃
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa using mem_range.mp hj
    rw [double]
    unfold p
    field_simp
    rw [Nat.cast_sub hj']
    ring
  rw [eq, sum_add_distrib, ← mul_sum, cum_conv]
  unfold cum
  ring

theorem cum_lower (n : ℕ) :
    (U n)^2 - (2-2/((n:ℝ)+2))*U n ≤ cum n := by
  induction n with
  | zero => norm_num [U, p, cum, C₂]
  | succ n ih =>
    let t : ℝ := (↑(n+1:ℕ):ℝ)
    have ht : 1 ≤ t := by unfold t; exact_mod_cast Nat.succ_pos n
    have ht' : 0 < t := by linarith
    have hs : (U (n+1))^2 - (U n)^2 ≤ 2*p (n+1)*U (n+1) := by
      rw [Us]; nlinarith [sq_nonneg (p (n+1))]
    have hb : 2*p (n+1) - 1/(t+1) ≤ 2/((n:ℝ)+2) - 2/(t+2) := by
      change 2 * (1/(2*t+1)) - _ ≤ _
      rw [show (n:ℝ)+2 = t+1 by unfold t; push_cast; ring]
      field_simp
      linarith
    have hu : 0 ≤ 2-2/((n:ℝ)+2) := by
      have hx : 2/((n:ℝ)+2) ≤ 2 := div_le_self (by norm_num)
        (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      linarith
    have hc : cum (n+1) = cum n + U (n+1)/(t+1) := by
      unfold cum
      rw [sum_range_succ C₂ (n+1), double]
    rw [hc, div_eq_mul_one_div (U (n+1))]
    have hmono := mul_le_mul_of_nonneg_left
      (show U n ≤ U (n+1) by rw [Us]; exact le_add_of_nonneg_right (pp _).le) hu
    have hh := mul_le_mul_of_nonneg_right hb (Up (n+1))
    change (U (n+1))^2 - (2-2/(t+2))*U (n+1) ≤ _
    linarith

theorem variance_floor {n : ℕ} (hn : 5 ≤ n) (hu : 24 ≤ U n) :
    (U n)^2/2 ≤ visitVariance n := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 ≤ C₃ n := by
    unfold C₃
    apply sum_nonneg
    intro i _
    rw [double]
    exact mul_nonneg (div_nonneg (Up _) (by positivity)) (pp _).le
  have ht : 5*cum n ≤ 2*C₃ n / p n := by
    unfold p
    rw [one_div, div_inv_eq_mul]
    nlinarith [triple n, mul_nonneg (sub_nonneg.mpr hn') h₀]
  have hl : (U n)^2 - 2*U n ≤ cum n := by
    linarith [cum_lower n, mul_nonneg (by positivity : 0 ≤ 2/((n:ℝ)+2)) (Up n)]
  have hμ : visits n ≤ 2*U n := by
    unfold visits p
    rw [double, one_div, div_inv_eq_mul]
    field_simp
    linarith
  have ha : 0 ≤ visits n := by
    unfold visits
    rw [double]
    exact div_nonneg (div_nonneg (Up _) (by positivity)) (pp _).le
  unfold visitVariance
  nlinarith [pow_le_pow_left₀ ha hμ 2]

/-- Survival to d is at least 1/(2 U_d). Only monotonicity up to 2d and
the last-visit decomposition at 2d are used. -/
theorem survival (d : ℕ) (S : ℕ → ℝ) (hS : ∀ j ≤ 2*d, S j ≤ 1)
    (hmono : ∀ j, d ≤ j → j ≤ 2*d → S j ≤ S d)
    (last : ∑ j ∈ range (2*d+1), p j * S (2*d-j) = 1) :
    1/2 ≤ U d * S d := by
  rw [show 2*d+1 = d+1+d by omega, sum_range_add] at last
  have hh : ∑ j ∈ range (d+1), p j*S (2*d-j) ≤ U d*S d := by
    unfold U
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hmono _ (by have := mem_range.mp hj; omega) (by omega)) (pp _).le
  have ht : ∑ j ∈ range d, p (d+1+j)*S (2*d-(d+1+j)) ≤ 1/2 := by
    calc
      _ ≤ ∑ _j ∈ range d, (1:ℝ)/(2*d+1) := by
        refine sum_le_sum fun j _ => ?_
        refine (mul_le_of_le_one_right (pp _).le (hS _ (by omega))).trans ?_
        unfold p
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) j]
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp; linarith
  linarith

end
end PhotonicMesh.Bridge
