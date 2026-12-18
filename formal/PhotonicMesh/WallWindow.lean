import PhotonicMesh.WallPartition
import PhotonicMesh.AlternatingBound

/-! Window estimates at the reflecting wall. In N-scaled units each rail
has marginal mass one. The arbitrary endpoint offset can even depend jointly
on the two exposed rails. -/
namespace PhotonicMesh.Bridge
noncomputable section
open Finset Real

variable {Ω : Type*} [Fintype Ω] {w : ℕ} {μ : Ω → ℝ} {X : ℕ → Ω → ℕ}

lemma U_harm (n : ℕ) : U n = (oddHarm (n+1) : ℝ) := by
  induction n with
  | zero => norm_num [U, p, oddHarm]
  | succ n ih =>
    rw [Us, ih, oddHarm_succ (n+1)]
    unfold p
    push_cast
    rfl

lemma log_U (w : ℕ) :
    log ((w:ℝ)+1)/2 ≤ U w ∧ U w ≤ 1 + log ((w:ℝ)+1) := by
  rw [U_harm]
  obtain ⟨h1,h2⟩ := Alternating.odd_bounds (w+1)
  have hl := log_add_one_le_harmonic (w+1)
  have hu := harmonic_le_one_add_log (w+1)
  push_cast at hl hu
  have hle := log_le_log (show 0 < (w:ℝ)+1 by positivity)
    (show (w:ℝ)+1 ≤ w+1+1 by linarith)
  constructor <;> linarith

lemma U_sum (w : ℕ) :
    2 * ∑ i ∈ range w, U i = (2*(w:ℝ)+1)*U w - (w+1) := by
  induction w with
  | zero => norm_num [U,p]
  | succ w ih =>
    rw [sum_range_succ,mul_add,ih,Us]
    unfold p
    push_cast
    field_simp
    ring

theorem raw_moments (h : Wall w μ X) :
    avg μ (total w X) = (w:ℝ) ∧
    avg μ (fun x => (total w X x)^2) = (2*(w:ℝ)+1)*(U w-1) := by
  have hm : avg μ (total w X) = (w:ℝ) := by
    unfold avg total
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range w, (1:ℝ) := sum_congr rfl fun i hi => h.marginal i (mem_range.mp hi)
      _ = _ := by simp
  have hn : avg μ (fun x => (total w X x)^2) + avg μ (total w X) =
      2 * ∑ i ∈ range w, U i := by
    unfold avg
    rw [← sum_add_distrib]
    have he (x : Ω) :
        μ x * (total w X x)^2 + μ x * total w X x =
        2 * ∑ i ∈ range w, ∑ j ∈ range (i+1), μ x * (mark X j x * mark X i x) := by
      unfold total
      rw [← mul_add, triangular _ _ (fun i _ => by unfold mark; split <;> norm_num)]
      simp only [mul_left_comm (μ x) 2,mul_sum]
    simp_rw [he]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    have eq : ∑ j ∈ range (i+1), p (i-j) = U i := by
      simpa [U] using sum_range_reflect p (i+1)
    rw [← eq]
    exact sum_congr rfl fun j hj => h.returns j i (Nat.le_of_lt_succ (mem_range.mp hj))
      (mem_range.mp hi)
  rw [hm,U_sum] at hn
  exact ⟨hm,by linarith⟩

theorem raw_bounds (h : Wall w μ X) :
    (w:ℝ)*log (w+1)-2*w ≤ avg μ (fun x => (total w X x)^2) ∧
    avg μ (fun x => (total w X x)^2) ≤ (2*(w:ℝ)+1)*log (w+1) := by
  rw [(raw_moments h).2]
  have hn := Nat.cast_nonneg (α:=ℝ) w
  obtain ⟨hl,hu⟩ := log_U w
  constructor <;> nlinarith [U_one w]

omit [Fintype Ω] in
lemma hit_pos {x : Ω} (hx : (hits w X x).Nonempty) : 1 ≤ total w X x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨hr, hz⟩ := mem_filter.mp hi
  have he : mark X i x = 1 := by simp [mark,hz]
  rw [← he]
  exact single_le_sum (f:=fun j => mark X j x)
    (fun j _ => by unfold mark; split <;> norm_num) hr

/-- Risk in a length-w window in defect spacings. On a path which hits
the wall, the signed reward is one half the visit count, up to arbitrary
endpoint terms and an absolute error controlled by C. -/
theorem window_floor (h : Wall w μ X) (Y : Ω → ℝ) (cmd : ℕ → ℕ → ℝ) (C : ℝ)
    (hY : ∀ x, (hits w X x).Nonempty →
      |Y x - (total w X x/2 - cmd (X 0 x) (X w x))| ≤ C) :
    (w:ℝ)*log (w+1) ≤ (7+32*C^2)*w + 32 * avg μ (fun x => (Y x)^2) := by
  let ε (x : Ω) := Y x - (total w X x/2 - cmd (X 0 x) (X w x))
  have he : ∑ x, μ x * ((1/2:ℝ)^2 * ((total w X x)^2 - 5*total w X x)) ≤
        ∑ x, μ x * (8*((Y x)^2 + C^2 * total w X x)) := by
    apply (partition_floor h (1/2) cmd ε).trans
    apply sum_le_sum
    intro x _
    have hp := h.positive x
    split
    next hh =>
      have hx : ε x ^2 ≤ C^2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hY x hh) 2
        rw [sq_abs] at this
        exact this
      rw [show (1/2:ℝ)*total w X x-cmd (X 0 x) (X w x)+ε x=Y x by unfold ε; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (hx.trans (le_mul_of_one_le_right (sq_nonneg _) (hit_pos hh)))) (by norm_num)) hp
    next =>
      have : 0 ≤ total w X x := sum_nonneg fun _ _ => by unfold mark; split <;> norm_num
      positivity
  have hm := (raw_moments h).1
  have hl := (raw_bounds h).1
  unfold avg at *
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (μ _) ((1/2:ℝ)^2),mul_left_comm (μ _) 5,
    mul_left_comm (μ _) 8,mul_left_comm (μ _) (C^2),← mul_sum] at he
  rw [hm] at he
  linarith

end
end PhotonicMesh.Bridge
