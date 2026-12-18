import PhotonicMesh.JointBudget
import PhotonicMesh.AxisBounds

/-! Attainment over all physical k-cut layouts and a single comparison
for the resulting optimal value. -/
namespace PhotonicMesh.Scale
open Finset Real PhotonicMesh.Pack PhotonicMesh.Screens PhotonicMesh.Route
open PhotonicMesh.Predict
noncomputable section
variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {n k r : ℕ} {ρ C c M : ℝ} {K : ℕ → Mat r}

def commands (V : ℕ → Submodule ℝ H) (S : Finset ℕ) : Submodule ℝ H where
  carrier := {x | served V S x}
  add_mem' := join
  zero_mem' := ⟨fun _ => 0,fun _ => zero_mem _,by simp⟩
  smul_mem' := by
    rintro a x ⟨g,hg,rfl⟩
    exact ⟨fun t => a • g t,fun t => (V t).smul_mem _ (hg t),Finset.smul_sum⟩

def valid (n k : ℕ) := (range (n+1)).powersetCard k
def target (V : ℕ → Submodule ℝ H) (f : ℕ → H) (n : ℕ) (S : Finset ℕ) :=
  let y := ∑ i ∈ range n, f i
  ‖y-(commands V S).starProjection y‖^2

def optimum (V : ℕ → Submodule ℝ H) (f : ℕ → H) (n k : ℕ) (R : ℝ) :=
  (∃ S ∈ valid n k, ∃ g, (∀ t, g t ∈ V t) ∧ ‖global n f g S‖^2 = R) ∧
  ∀ S ∈ valid n k, ∀ g, (∀ t, g t ∈ V t) → R ≤ ‖global n f g S‖^2

theorem attained (V : ℕ → Submodule ℝ H) (f : ℕ → H) (hn : k ≤ n+1) :
    ∃ R, optimum V f n k R := by
  have hne : (valid n k).Nonempty := ⟨range k,mem_powersetCard.mpr ⟨range_mono hn,card_range _⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image _ (target V f n) hne
  refine ⟨target V f n S,?_,?_⟩
  · have hv : served V S ((commands V S).starProjection (∑ i ∈ range n,f i)) :=
      (commands V S).starProjection_apply_mem _
    obtain ⟨g,hg,he⟩ := hv
    exact ⟨S,hs,g,hg,by simp only [global,target,he]⟩
  intro T ht g hg
  exact (hmin T ht).trans (best (commands V T) _ (show served V T (∑ i ∈ T,g i) from ⟨g,hg,rfl⟩))

structure Input (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (V : ℕ → Submodule ℝ H) (f : ℕ → H) (n a b t : ℕ) (D : ℝ) where
  path : Paths H E Ω V f n a b t
  increments : ∀ x, envelope (diff path x) D

/-- All constants in the comparison are independent of n and k for fixed
kernel parameters. All distributions and cut-space maps are explicit inputs. -/
theorem joint (h : separates V) (hf : ∀ i, f i ∈ V i) (hk : 1 ≤ k)
    (hn : 4096*k ≤ n) (hr : r = n/(4096*k))
    (hp : 0 ≤ ρ) (hc : 0 < c) (hm : 0 ≤ M) (hC : 0 ≤ C)
    (hK : floorAt r K (c*(r:ℝ)^2*ρ))
    (edge : Boundary H E Ω n k ρ M V f)
    (turns : ∀ i < 2*k, TurnView H E Ω n k r (left (n/4) (16*r) i) V f K)
    (loc : ℕ → ℕ) (low : ∀ i < k, 2*k*loc i ≤ (2*i+1)*n+k)
    (high : ∀ i < k, (2*i+1)*n ≤ 2*k*loc i+k)
    (front : Input H E Ω V f n 0 (loc 0) (loc 0) (C*ρ))
    (views : ∀ a ∈ centres k loc, ∀ b, a < b → b ≤ n → b-a ≤ n/k+1 →
       Input H E Ω V f n a b a (C*ρ)) :
    ∃ R, optimum V f n k R ∧ J n k r ρ ≤ (512+(1+M)*(1006632960/c))*R ∧
      R ≤ (36+480*8192^2*C)*J n k r ρ := by
  obtain ⟨R,hopt⟩ := attained V f (by omega : k ≤ n+1)
  refine ⟨R,hopt,?_,?_⟩
  · obtain ⟨S,hs,g,hg,he⟩ := hopt.1
    rw [← he]
    exact all_layouts h hf hk hn hr hp hc hm hK edge turns S (mem_powersetCard.mp hs).2 g hg
  have hd := rounded_layout h hf hk hn hr hp hC loc low high
    (construct front.path front.increments).some
    (fun a ha b hab hbn hs => (construct (views a ha b hab hbn hs).path
      (views a ha b hab hbn hs).increments).some)
  obtain ⟨hcard,g,hg,hu⟩ := hd
  refine (hopt.2 _ (mem_powersetCard.mpr ⟨?_,hcard⟩) g hg).trans hu
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  rw [mem_range] at hi ⊢
  by_contra! he
  have hh := Nat.mul_le_mul_left (2*k) he
  have hh' := Nat.mul_le_mul_right n hi
  rw [Nat.succ_eq_add_one] at hh'
  nlinarith [low i hi]

end
end PhotonicMesh.Scale
