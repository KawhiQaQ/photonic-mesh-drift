import PhotonicMesh.BridgeLaw

/-! All-duration return count estimate. The bridge offset may be an arbitrary
function of the two exterior paths. No survival bound or large duration
hypothesis is used. -/
namespace PhotonicMesh.Bridge
open Finset
noncomputable section

theorem U_one (n : ℕ) : 1 ≤ U n := by
  induction n with
  | zero => norm_num [U,p]
  | succ n ih => rw [Us]; linarith [pp (n+1)]

theorem cum_half (n : ℕ) :
    (U n)^2 - 1/2 + U n / (2*((n:ℝ)+1)) ≤ cum n := by
  induction n with
  | zero => norm_num [U,p,cum,C₂]
  | succ n ih =>
    let t : ℝ := (n:ℝ)+1
    let y := U (n+1)
    have ht : 0 < t := by unfold t; positivity
    have hy : 1 ≤ y := U_one _
    have hprev : U n = y-1/(2*t+1) := by
      unfold y t
      rw [Us]
      simp [p]
    have hsum : cum (n+1) = cum n + y/(t+1) := by
      unfold cum
      rw [sum_range_succ C₂ (n+1), double]
      simp [y,t]
    rw [hsum, Nat.cast_succ]
    rw [hprev] at ih
    refine le_trans ?_ (add_le_add_left ih (y/(t+1)))
    change y^2 - 1/2 + y/(2*(t+1)) ≤
      (y-1/(2*t+1))^2 - 1/2 + (y-1/(2*t+1))/(2*t) + y/(t+1)
    rw [← sub_nonneg]
    convert (show 0 ≤ (2*y*t+y-t-1)/(2*t*(t+1)*(2*t+1)^2) from
      div_nonneg (by nlinarith) (by positivity)) using 1
    field_simp
    ring

def second (n : ℕ) := 2*C₃ n / p n - visits n

theorem variance_uniform (n : ℕ) : second n ≤ 4 * visitVariance n + 5 * visits n := by
  have hu : 0 ≤ 2*(U n)^2 + 4*U n - 9 + 11*U n / ((n:ℝ)+1) := by
    by_cases h : 2 ≤ n
    · have h₁ : U 2 ≤ U n :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => (pp j).le)
      have h₂ : 3/2 ≤ U 2 := by norm_num [U,p,sum_range_succ]
      have hb : 0 ≤ 11*U n / ((n:ℝ)+1) := by have := Up n; positivity
      nlinarith
    · interval_cases n <;> norm_num [U,p,sum_range_succ]
  have hh : 0 ≤ 18*cum n - 4*((2*(n:ℝ)+1)*(2*n+3)/((n:ℝ)+1)^2)*(U n)^2
      + 2*(2*n+3)/((n:ℝ)+1)*U n := by
    have he : 18*cum n - 4*((2*(n:ℝ)+1)*(2*n+3)/((n:ℝ)+1)^2)*(U n)^2
        + 2*(2*n+3)/((n:ℝ)+1)*U n =
        18*(cum n - ((U n)^2 - 1/2 + U n / (2*((n:ℝ)+1)))) +
        (2*(U n)^2 + 4*U n - 9 + 11*U n/((n:ℝ)+1)) + 4*(U n)^2/((n:ℝ)+1)^2 := by
      field_simp
      ring
    rw [he]
    have := sub_nonneg.mpr (cum_half n)
    positivity
  have hc : C₃ n = 3*cum n/(2*(n:ℝ)+3) := by
    rw [eq_div_iff (by positivity),mul_comm]; exact triple n
  rw [← sub_nonneg]
  convert (mul_nonneg (show 0 ≤ (2*(n:ℝ)+1)/(2*n+3) by positivity) hh) using 1
  unfold second visitVariance visits p
  rw [hc,double]
  field_simp
  ring

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {μ : Ω → ℝ} {I : ℕ → Ω → ℝ}

theorem all_offsets (h : Law n μ I) (a b : ℝ) :
    a^2 * ∑ ω, μ ω * ((count n I ω)^2 - 5 * count n I ω) ≤
      4 * ∑ ω, μ ω * (a * count n I ω - b)^2 := by
  have hs : ∑ ω, μ ω * (count n I ω)^2 = second n := by
    unfold second
    linarith [second_moment h]
  have he (ω : Ω) : μ ω * (a * count n I ω - b)^2 =
      a^2 * (μ ω * (count n I ω)^2) -
      2*a*b*(μ ω * count n I ω) + b^2 * μ ω := by ring
  simp_rw [he, mul_sub (μ _) ((count _ _ _) ^ 2), mul_left_comm (μ _) 5]
  rw [sum_sub_distrib,← mul_sum, sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
      ← mul_sum,h.mass,hs,first_moment h]
  have ht := variance_uniform n
  rw [show visitVariance n = second n - (visits n)^2 by rfl] at ht
  nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg a), sq_nonneg (a*visits n-b)]

theorem any_duration (h : Law n μ I) (a b : ℝ) (ε : Ω → ℝ) :
    a^2 * ∑ ω, μ ω * ((count n I ω)^2 - 5 * count n I ω) ≤
      8 * ((∑ ω, μ ω * (a * count n I ω - b + ε ω)^2) + ∑ ω, μ ω * ε ω ^ 2) := by
  refine (all_offsets h a b).trans ?_
  rw [← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  nlinarith only [mul_nonneg (h.nonneg ω) (sq_nonneg (a*count n I ω - b + 2*ε ω))]

end
end PhotonicMesh.Bridge
