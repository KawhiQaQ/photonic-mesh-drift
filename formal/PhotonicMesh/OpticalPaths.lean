import PhotonicMesh.RaySpace
import PhotonicMesh.ProductLaw

/-! Optical -> stochastic -> path Hilbert space. Each time step may
contain an arbitrary finite list of two-mode gates, including none. -/
open Matrix Finset PhotonicMesh.Rays
noncomputable section
namespace PhotonicMesh.Sample
variable {n : ℕ}
abbrev D (n : ℕ) := R n → ℝ

def realMix (g : Gate n) (v : D n) (i : R n) : ℝ :=
  let a := v (g.order.symm (.inl 0))
  let b := v (g.order.symm (.inl 1))
  match g.order i with
  | .inl j => ![(a+g.k*b)/(g.k+1),(b+g.k*a)/(g.k+1)] j
  | .inr _ => v i

lemma real_mass (g : Gate n) (v : D n) : ∑ i, realMix g v i = ∑ i, v i := by
  have hp := g.pos
  rw [← Equiv.sum_comp g.order.symm,← Equiv.sum_comp g.order.symm v]
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,realMix]
  field_simp; ring

lemma real_nonneg (g : Gate n) (v : D n) (h : ∀ i, 0 ≤ v i) (i : R n) :
    0 ≤ realMix g v i := by
  have hp := g.pos
  obtain ⟨j,rfl⟩ := g.order.symm.surjective i
  cases j with
  | inl j =>
    have a := h (g.order.symm (.inl 0))
    have b := h (g.order.symm (.inl 1))
    fin_cases j <;> simp [realMix] <;> positivity
  | inr j => simpa [realMix] using h (g.order.symm (.inr j))

lemma real_expand (g : Gate n) (f : R n → D n) (w : D n) (i : R n) :
    realMix g (fun r => ∑ j, f j r * w j) i =
      ∑ j, realMix g (f j) i * w j := by
  obtain ⟨r,rfl⟩ := g.order.symm.surjective i
  cases r with
  | inl r =>
    fin_cases r <;> simp [-Fintype.sum_sum_type,realMix,mul_sum,← sum_add_distrib,sum_div]
    all_goals exact sum_congr rfl fun j _ => by ring
  | inr r => simp [realMix]

def sweep : List (Gate n) → D n → D n
  | [],v => v
  | g::gs,v => realMix g (sweep gs v)

lemma lin (gs : List (Gate n)) (v : D n) :
    sweep gs v = fun i => ∑ j, sweep gs (mark j) i * v j := by
  induction gs with
  | nil => funext i; simp [sweep,mark,ite_mul]
  | cons g gs ih =>
    funext i
    simp only [sweep]
    rw [ih,real_expand]

lemma mass (gs : List (Gate n)) (v : D n) : ∑ i, sweep gs v i = ∑ i, v i := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [sweep,real_mass,ih]

lemma ones (gs : List (Gate n)) : sweep gs (fun _ => 1) = fun _ => 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep,ih]
    funext i
    have hp := g.pos
    have e : (1+g.k)/(g.k+1) = 1 := by field_simp; ring
    obtain ⟨r,rfl⟩ := g.order.symm.surjective i
    cases r with
    | inl r => fin_cases r <;> simp [realMix,e]
    | inr r => simp [realMix]

lemma nonneg (gs : List (Gate n)) (j i : R n) : 0 ≤ sweep gs (mark j) i := by
  induction gs generalizing i with
  | nil => simp [sweep,mark]; split <;> norm_num
  | cons g gs ih => exact real_nonneg g _ ih _

variable (layout : ℕ → List (Gate n))

def chain : Chain (R n) where
  K t i j := sweep (layout t) (mark j) i
  positive t i j := nonneg _ j i
  row t i := by
    have h := congrFun (lin (layout t) (fun _ => 1)) i
    simpa [ones] using h.symm
  col t j := by rw [mass]; simp [mark]

def segment (a : ℕ) : ℕ → List (Gate n)
  | 0 => []
  | b+1 => if a ≤ b then segment a b ++ layout b else []

lemma sweeps (a b : ℕ) (v : D n) :
    sweep (segment layout a b) v = walk (chain layout) a b v := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    have app (p q : List (Gate n)) : sweep (p++q) v = sweep p (sweep q v) := by
      induction p with
      | nil => rfl
      | cons => simp_all only [List.cons_append,sweep]
    rw [segment,walk]
    split
    · rw [app,ih,lin (layout b)]
      rfl
    · rfl

lemma sweep_matches (gs : List (Gate n)) (v : D n) :
    population (fun j => (v j:ℂ)) gs.reverse = fun j => (sweep gs v j : ℂ) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons,show ∀ w : R n → ℂ, population w (gs.reverse ++ [g]) =
      mix g (population w gs.reverse) by intro w; simp [population],ih,sweep]
    funext i
    obtain ⟨r,rfl⟩ := g.order.symm.surjective i
    cases r with
    | inl r => fin_cases r <;> simp [realMix,mix]
    | inr r => simp [realMix,mix]

/-- Both sides are uncentered. Screen functions may have either sign. -/
theorem integrated_pair {T a b : ℕ} (ha : a ≤ b) (hb : b ≤ T) (f g : D n) :
    let L := histories (chain layout) T
    (draw (diagonal (fun i => (g i:ℂ))) (segment layout a b) 1 *
      diagonal (fun i => (f i:ℂ))).trace =
    (inner ℝ (command L a f) (command L b g) : ℂ) := by
  dsimp only
  rw [product_integral,mesh_pull,conjTranspose_one,one_mul,mul_one,diagonal_mul_diagonal,
      trace_diagonal,sweep_matches,sweeps,moments _ ha,min_eq_left (ha.trans hb),min_eq_left hb]
  simp [Complex.ofReal_sum,mul_comm]
def opticalPair (f : ℕ → D n) (a b : ℕ) :=
  let l := min a b
  let r := max a b
  (draw (diagonal (fun i => (f r i:ℂ))) (segment layout l r) 1 *
      diagonal (fun i => (f l i:ℂ))).trace.re

theorem integrated_cost {T : ℕ} (S : Finset ℕ) (hs : ∀ t ∈ S, t ≤ T) (f : ℕ → D n) :
    let L := histories (chain layout) T
    (∑ a ∈ S, ∑ b ∈ S, opticalPair layout f a b) =
      ∑ w, L.μ w * (∑ t ∈ S, f t (L.x (min t T) w))^2 := by
  let L := histories (chain layout) T
  dsimp only
  rw [← path_cost,← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun a ha => ?_
  rw [inner_sum]
  refine sum_congr rfl fun b hb => ?_
  unfold opticalPair
  dsimp only
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,integrated_pair layout h (hs b hb),Complex.ofReal_re]
  · rw [min_eq_right h,max_eq_left h,integrated_pair layout h (hs a ha),Complex.ofReal_re,
      real_inner_comm]
end PhotonicMesh.Sample
