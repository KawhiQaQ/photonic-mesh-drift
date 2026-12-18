import PhotonicMesh.ReturnBridge

/-! The wall-to-wall visit count under a finite bridge law. The supplied
two-time probabilities are products of three return probabilities divided
by the conditioning probability. -/
namespace PhotonicMesh.Bridge
noncomputable section
open Finset

variable {Ω : Type*} [Fintype Ω]

def count (n : ℕ) (I : ℕ → Ω → ℝ) (ω : Ω) := ∑ i ∈ range (n+1), I i ω

structure Law (n : ℕ) (μ : Ω → ℝ) (I : ℕ → Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  mass : ∑ ω, μ ω = 1
  indicator : ∀ i ≤ n, ∀ ω, I i ω ^ 2 = I i ω
  joint : ∀ i ≤ n, ∀ j ≤ i,
    ∑ ω, μ ω * (I j ω * I i ω) = p j * p (i-j) * p (n-i) / p n

variable {n : ℕ} {μ : Ω → ℝ} {I : ℕ → Ω → ℝ}

lemma first_moment (h : Law n μ I) : ∑ ω, μ ω * count n I ω = visits n := by
  simp only [count,mul_sum]
  rw [sum_comm]
  unfold visits C₂
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h' : i ≤ n := by simpa using mem_range.mp hi
  have hh := h.joint i h' i le_rfl
  simp only [Nat.sub_self,show p 0=1 by norm_num [p],mul_one,← sq,h.indicator i h'] at hh
  exact hh

lemma triangular (f : ℕ → ℝ) (m : ℕ) (hf : ∀ i < m, f i ^ 2 = f i) :
    (∑ i ∈ range m, f i)^2 + (∑ i ∈ range m, f i) =
    2 * ∑ i ∈ range m, ∑ j ∈ range (i+1), f j * f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun i hi => hf i (by omega))
    rw [sum_range_succ, sum_range_succ (f:=fun i => ∑ j ∈ range (i+1), f j * f i)]
    rw [← sum_mul, sum_range_succ]
    nlinarith [hf m (by omega)]

lemma second_moment (h : Law n μ I) :
    (∑ ω, μ ω * (count n I ω)^2) + visits n = 2 * C₃ n / p n := by
  rw [← first_moment h, ← sum_add_distrib]
  have eq (ω : Ω) :
      μ ω * (count n I ω)^2 + μ ω * count n I ω =
        2 * ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), μ ω * (I j ω * I i ω) := by
    unfold count
    rw [← mul_add, triangular _ _ (fun i hi => h.indicator i (by omega) ω)]
    simp only [mul_left_comm (μ ω) 2, mul_sum]
  simp_rw [eq]
  rw [← mul_sum, sum_comm, mul_div_assoc, C₃, sum_div]
  apply congrArg (2 * ·)
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,C₂,sum_mul,sum_div]
  refine sum_congr rfl fun j hj => ?_
  exact h.joint i (Nat.le_of_lt_succ (mem_range.mp hi)) j
    (Nat.le_of_lt_succ (mem_range.mp hj))

theorem bridge_variance (h : Law n μ I) :
    (∑ ω, μ ω * (count n I ω - visits n)^2) = visitVariance n := by
  have eq (ω : Ω) : μ ω * (count n I ω - visits n)^2 =
      μ ω * (count n I ω)^2 - (μ ω * count n I ω)*(2*visits n) +
      μ ω * (visits n)^2 := by ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h.mass,first_moment h]
  unfold visitVariance
  linarith [second_moment h]

theorem bridge_floor (h : Law n μ I) (hn : 5 ≤ n) (hu : 24 ≤ U n) (a b : ℝ) :
    a^2 * (U n)^2 / 2 ≤ ∑ ω, μ ω * (a * count n I ω - b)^2 := by
  have hzero : ∑ ω, μ ω * (count n I ω - visits n) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, first_moment h, h.mass,one_mul,sub_self]
  have he (ω : Ω) : μ ω * (a * count n I ω - b)^2 =
      a^2 * (μ ω * (count n I ω - visits n)^2) +
      2*a*(a*visits n-b)*(μ ω * (count n I ω-visits n)) + (a*visits n-b)^2 * μ ω := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h.mass,hzero,bridge_variance h]
  nlinarith [mul_le_mul_of_nonneg_left (variance_floor hn hu) (sq_nonneg a),
    sq_nonneg (a*visits n-b)]


/-- A nonuniform field induces an arbitrary error ε on the selected paths.
The offset b can depend on all exposed information outside the bridge. -/
theorem perturbed_bridge (h : Law n μ I) (hn : 5 ≤ n) (hu : 24 ≤ U n) (a b : ℝ)
    (ε : Ω → ℝ) :
    a^2 * (U n)^2 / 4 - (∑ ω, μ ω * ε ω ^ 2) ≤
      ∑ ω, μ ω * (a * count n I ω - b + ε ω)^2 := by
  have hp : (∑ ω, μ ω * (a * count n I ω - b)^2) ≤
      2*(∑ ω, μ ω * (a * count n I ω - b + ε ω)^2) +
      2*(∑ ω, μ ω * ε ω ^ 2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    nlinarith only [mul_nonneg (h.nonneg ω) (sq_nonneg (a*count n I ω - b + 2*ε ω))]
  linarith [bridge_floor h hn hu a b]

end
end PhotonicMesh.Bridge
