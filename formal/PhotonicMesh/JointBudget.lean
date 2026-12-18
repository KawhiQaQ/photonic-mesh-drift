import PhotonicMesh.ScaleKernels
import PhotonicMesh.DenseUpper

/-! Width and budget growing jointly. Finite-dimensional path model with
explicit small-scale kernel, renewal and hardware interfaces. -/
namespace PhotonicMesh.Scale
open Real Finset PhotonicMesh.Pack PhotonicMesh.Screens PhotonicMesh.Route
open PhotonicMesh.Predict PhotonicMesh.Bridge
noncomputable section
variable {n k r w : ℕ} {ρ c C M : ℝ}

lemma convert_bulk (hk : 1 ≤ k) (hn : 4096*k ≤ n) (hr : r = n/(4096*k))
    (hp : 0 ≤ ρ) (hc : 0 < c) {R : ℝ}
    (h : (k:ℝ)*r*(harmonic k:ℝ)*(c*(r:ℝ)^2*ρ)/40960 ≤ R) :
    body n k r ρ ≤ (1006632960/c)*R := by
  have hu : (n:ℝ) ≤ 8192*r*k := by exact_mod_cast (dimensions hk hn hr).2.2.1
  have hl : 0 ≤ 1+log k := by linarith [log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)]
  have hs := mul_le_mul hu (harmonic_factor hk) hl (by positivity)
  unfold body
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ c*(r:ℝ)^2*ρ by positivity)]

variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {K : ℕ → Mat r}

/-- For a smooth or exponential covariance use a single test coordinate
at the wall. For normalized heat use only the turn contribution. -/
def Boundary (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (n k : ℕ) (ρ M : ℝ) (V : ℕ → Submodule ℝ H) (f : ℕ → H) : Prop :=
  (∃ w L C, w = Nat.sqrt (n/k) ∧ 0 ≤ C ∧ closeToOne L w n C ∧
    2*(15+64*C^2) ≤ 1+log ((n:ℝ)/k) ∧
    Nonempty (∀ i < n/(2*w), WallView H E Ω n w (left 0 (2*w) i) V f L)) ∨
  (∃ b : ℝ, 0 < b ∧ 0 < Heat.mass (b/n) ∧ ρ = (Heat.mass (b/n))⁻¹ ∧ M = (b⁻¹+2)*8192^2)

theorem all_layouts (h : separates V) (hf : ∀ i, f i ∈ V i) (hk : 1 ≤ k)
    (hn : 4096*k ≤ n) (hr : r = n/(4096*k))
    (hp : 0 ≤ ρ) (hc : 0 < c) (hm : 0 ≤ M)
    (hK : floorAt r K (c*(r:ℝ)^2*ρ))
    (edge : Boundary H E Ω n k ρ M V f)
    (turns : ∀ i < 2*k, TurnView H E Ω n k r (left (n/4) (16*r) i) V f K)
    (S : Finset ℕ) (hS : S.card = k) (g : ℕ → H) (hg : ∀ t, g t ∈ V t) :
    J n k r ρ ≤ (512 + (1+M)*(1006632960/c))*‖global n f g S‖^2 := by
  subst k
  obtain ⟨hrp,hcomp,_⟩ := dimensions hk hn hr
  have hmain := convert_bulk hk hn hr hp hc
    (bulk_lower h hf hg S hk hrp hcomp hK (by positivity) turns)
  have hnz := sq_nonneg ‖global n f g S‖
  have he : rim n S.card ≤ 512*‖global n f g S‖^2 + M*body n S.card r ρ := by
    rcases edge with ⟨w,L,C,hw,hc',hl,hu,⟨v⟩⟩ | ⟨b,hb,hd,hp',hm'⟩
    · have hv := wall_spacing h hf hg S hk (by omega : 64*S.card ≤ n) hw hc' hl v
      have hpos := mul_nonneg hm (largeEnough (r:=r) hk (by omega : S.card ≤ n) hp).2
      unfold rim
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]
    · rw [hp',hm']
      linarith [thermal_dominates hk hn hr hb hd]
  unfold J
  linarith [mul_le_mul_of_nonneg_left hmain hm]

theorem rounded_layout (h : separates V) (hf : ∀ i, f i ∈ V i) (hk : 1 ≤ k)
    (hn : 4096*k ≤ n) (hr : r = n/(4096*k)) (hp : 0 ≤ ρ) (hC : 0 ≤ C)
    (loc : ℕ → ℕ) (low : ∀ i < k, 2*k*loc i ≤ (2*i+1)*n+k)
    (high : ∀ i < k, (2*i+1)*n ≤ 2*k*loc i+k)
    (front : Decoder H E Ω V f n 0 (loc 0) (loc 0) (C*ρ))
    (views : ∀ a ∈ centres k loc, ∀ b, a < b → b ≤ n → b-a ≤ n/k+1 →
       Decoder H E Ω V f n a b a (C*ρ)) :
    (centres k loc).card = k ∧ ∃ g, (∀ i, g i ∈ V i) ∧
      ‖global n f g (centres k loc)‖^2 ≤ (36+480*8192^2*C)*J n k r ρ := by
  obtain ⟨hcard,hsp⟩ := rounded hk (by omega : 2*k ≤ n) low high
  obtain ⟨g,hg,hcost⟩ := spacing_upper h hf hsp (mul_nonneg hC hp) (Nat.succ_pos _) front views
  exact ⟨hcard,g,hg,hcost.trans (upper hk hn hr rfl hp hC)⟩

end
end PhotonicMesh.Scale
