import PhotonicMesh.UpperArm

/-! Endpoint and wall laws imply an exact squared loss for the sum of the
upper-arm phase increments over complete supported histories. -/
namespace PhotonicMesh.Upper
open Finset
variable {Ω : Type*} [Fintype Ω] {m : ℕ}

theorem cone_weights {n c j p : ℕ} (hc : c < n) (hp : p ≤ j) :
    (j < c → clementsK n (n-2-p) (c-1-j) =
      clementsK (c+1) (c-1-p) (j+1)) ∧
    (j < n-1-c → clementsK n (n-2-p) (c+1+j) =
      clementsK (n-c) (n-c-2-p) (j+1)) := by
  unfold clementsK
  constructor <;> intro <;> omega

def visit (x : Ω → ℕ → ℕ) (i : ℕ) (w : Ω) := bottom (2*i) (x w (2*i))
def visits (x : Ω → ℕ → ℕ) (m : ℕ) (w : Ω) := ∑ i ∈ range m, visit x i w

/-- Only joint laws of two observations. Marginal mass is one per rail.
The last two identities use the flat outgoing cone of the shorter mesh. -/
structure RayLaw (m : ℕ) (x : Ω → ℕ → ℕ) (μ : Ω → ℚ) : Prop where
  size : 0 < m
  support : ∀ w t, t < 2*m → legal (2*m) t (x w t) (x w (t+1))
  rail : ∀ t ≤ 2*m, ∀ g : ℕ → ℚ, (∑ w, μ w * g (x w t)) = ∑ d ∈ range (2*m), g d
  flat : ∀ u v : ℕ → ℚ, (∑ w, μ w * (u (x w 0) * v (x w (2*m)))) =
    (∑ d ∈ range (2*m), u d) * (∑ d ∈ range (2*m), v d) / (2*m)
  wall : ∀ i < m, ∀ j < m,
    (∑ w, μ w * (visit x i w * visit x j w)) =
      wallRay m (min i j) true (2*(max i j - min i j)) 0
  incoming : ∀ i < m, ∀ g : ℕ → ℚ, (∑ w, μ w * (visit x i w * g (x w 0))) =
    dot (2*m) (cap 0 i) g
  outgoing : ∀ i < m, ∀ g : ℕ → ℚ, (∑ w, μ w * (visit x i w * g (x w (2*m)))) =
    dot (2*m) (cap 1 (m-1-i)) g

variable {x : Ω → ℕ → ℕ} {μ : Ω → ℚ}

lemma walls (h : RayLaw m x μ) :
    (∑ w, μ w * (visits x m w)^2) = 2 * wallEnergy m + m := by
  have aux (i j : ℕ) (hi : i ∈ range m) (hj : j ∈ range m) :
      (∑ w, μ w * (visit x i w * visit x j w)) = 2 * wallGram m i j := by
    simp only [mem_range] at hi hj
    rw [h.wall i hi j hj, wall_return _ (by omega),wallGram_eq hi hj,clementsDefectGram_eq]
    rw [show (if i ≤ j then j-i else i-j) = max i j - min i j by split <;> omega]
    set k := max i j - min i j
    field_simp; ring
  have hs : (∑ w, μ w * (visits x m w)^2) =
      ∑ i ∈ range m, ∑ j ∈ range m, 2 * wallGram m i j := by
    simp_rw [visits,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j hj => aux i j hi hj
  rw [hs,wallEnergy]
  simp_rw [← mul_sum]
  ring

lemma ends (h : RayLaw m x μ) (u v : ℕ → ℚ) :
    (∑ w, μ w * (visits x m w * u (x w 0))) = dot (2*m) (profile 0 m) u ∧
    (∑ w, μ w * (visits x m w * v (x w (2*m)))) = dot (2*m) (profile 1 m) v := by
  constructor
  · simp_rw [visits,sum_mul,mul_sum]
    rw [sum_comm, sum_congr rfl (fun i hi => h.incoming i (mem_range.mp hi) u)]
    simp_rw [dot,profile,sum_mul]
    rw [sum_comm]
  · simp_rw [visits,sum_mul,mul_sum]
    rw [sum_comm, sum_congr rfl (fun i hi => h.outgoing i (mem_range.mp hi) v),
        sum_range_reflect (fun i => dot (2*m) (cap 1 i) v)]
    simp_rw [dot,profile,sum_mul]
    rw [sum_comm]

def square (x : Ω → ℕ → ℕ) (μ : Ω → ℚ) (m : ℕ) (u v : ℕ → ℚ) :=
  ∑ w, μ w * (visits x m w - 1/2 - u (x w 0) - v (x w (2*m)))^2

theorem square_value (h : RayLaw m x μ) (u v : ℕ → ℚ)
    (hu : (∑ d ∈ range (2*m), u d) = 0) (hv : (∑ d ∈ range (2*m), v d) = 0) :
    square x μ m u v = residual m u v := by
  have h0 := h.rail 0 (by omega) (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h0
  have h1 := (ends h (fun _ => 1) v).1
  simp only [dot,mul_one,cap_mean (a:=0) (by decide)] at h1
  have hf := h.flat u v
  rw [hu,zero_mul,zero_div] at hf
  have hl := h.rail 0 (by omega) u
  have hr := h.rail (2*m) le_rfl v
  rw [hu] at hl
  rw [hv] at hr
  have expand (b s t a : ℚ) :
      a * (b - 1/2 - s - t)^2 = a*b^2 + a/4 - a*b + a*(s*s) + a*(t*t) -
        2*(a*(b*s)+a*(b*t)) + a*s + a*t + 2*(a*(s*t)) := by ring
  unfold square
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
  rw [walls h,h0,h1,(ends h u v).1,(ends h u v).2,hf,hl,hr,
      h.rail 0 (by omega) (fun i => u i * u i), h.rail (2*m) le_rfl (fun i => v i * v i)]
  unfold residual dot
  push_cast; ring

def phaseLoss (x : Ω → ℕ → ℕ) (μ : Ω → ℚ) (m : ℕ) (a b : ℕ → ℚ) :=
  ∑ w, μ w * ((∑ t ∈ range (2*m), reward t (x w (t+1))) -
    ((m:ℚ)-1/2) + a (x w 0) + b (x w (2*m)))^2

lemma shift_zero (m : ℕ) : ∑ i ∈ range (2*m), shift m i = 0 := by
  unfold shift
  rw [← sum_div,sum_sub_distrib,(ramp_moments m).1,sum_const,card_range,nsmul_eq_mul]
  push_cast; ring

lemma phase_to_square (h : RayLaw m x μ) (a b : ℕ → ℚ) :
    phaseLoss x μ m a b = square x μ m (fun i => a i - shift m i)
      (fun i => b i + shift m i) := by
  refine sum_congr rfl fun w _ => ?_
  rw [path h.size (x w) (h.support w)]
  simp only [visits,visit,shift]
  ring

theorem external_phase (h : RayLaw m x μ) :
    phaseLoss x μ m (fun _ => 0) (fun _ => 0) =
    (m:ℚ)^3/3 - 7*m/3 + (2*m+1/2)*oddHarm m := by
  rw [phase_to_square h]
  simp only [zero_sub,zero_add]
  rw [square_value h _ _ (by rw [sum_neg_distrib,shift_zero,neg_zero]) (shift_zero m),
    uncorrected]

theorem external_ports (h : RayLaw m x μ) :
    let E := (2*(m:ℚ)+1)*oddHarm m - 7*m/2 + harm m/2
    (∃ a b : ℕ → ℚ, (∑ i ∈ range (2*m), a i) = 0 ∧
      (∑ i ∈ range (2*m), b i) = 0 ∧ phaseLoss x μ m a b = E) ∧
    ∀ a b : ℕ → ℚ, (∑ i ∈ range (2*m), a i) = 0 →
      (∑ i ∈ range (2*m), b i) = 0 → E ≤ phaseLoss x μ m a b := by
  have z (a : ℕ) (ha : a ≤ 1) : (∑ d ∈ range (2*m), fitted a m d) = 0 := by
    unfold fitted
    rw [sum_sub_distrib,cap_mean ha,sum_const,card_range,nsmul_eq_mul]
    push_cast; ring
  dsimp only
  constructor
  · refine ⟨fun i => fitted 0 m i + shift m i,fun i => fitted 1 m i - shift m i,
      by rw [sum_add_distrib,z 0 (by decide),shift_zero,add_zero],
      by rw [sum_sub_distrib,z 1 le_rfl,shift_zero,sub_zero],?_⟩
    rw [phase_to_square h]
    simp only [add_sub_cancel_right,sub_add_cancel]
    rw [square_value h _ _ (z 0 (by decide)) (z 1 le_rfl),(minimum m).1]
  · intro a b ha hb
    have u : (∑ i ∈ range (2*m), (a i - shift m i)) = 0 := by
      rw [sum_sub_distrib,ha,shift_zero,sub_zero]
    have v : (∑ i ∈ range (2*m), (b i + shift m i)) = 0 := by
      rw [sum_add_distrib,hb,shift_zero,add_zero]
    rw [phase_to_square h,square_value h _ _ u v,← (minimum m).1]
    exact (minimum m).2 _ _ u v

end PhotonicMesh.Upper
