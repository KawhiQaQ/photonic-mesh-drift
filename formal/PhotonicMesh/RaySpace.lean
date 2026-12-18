import PhotonicMesh.CutSpaces

/-! Construct a finite ensemble, with mass one per rail, for any sequence
of doubly stochastic columns. Its pair moments are exact products of columns. -/
namespace PhotonicMesh.Rays
noncomputable section
open Finset PhotonicMesh.Screens
variable {I : Type} [Fintype I]
structure Chain (I : Type) [Fintype I] where
  K : ℕ → I → I → ℝ
  positive : ∀ t i j, 0 ≤ K t i j
  row : ∀ t i, ∑ j, K t i j = 1
  col : ∀ t j, ∑ i, K t i j = 1

variable (C : Chain I)

def step (t : ℕ) (f : I → ℝ) (i : I) := ∑ j, C.K t i j * f j
def walk (a : ℕ) : ℕ → (I → ℝ) → (I → ℝ)
  | 0,f => f
  | t+1,f => if a ≤ t then walk a t (step C t f) else f

lemma next {a b : ℕ} (h : a ≤ b) (f : I → ℝ) :
    walk C a (b+1) f = walk C a b (step C b f) := by rw [walk,ite_eq_left h]

lemma same (a : ℕ) (f : I → ℝ) : walk C a a f = f := by
  cases a with
  | zero => rfl
  | succ t => simp [walk]

lemma compose {a t b : ℕ} (ha : a ≤ t) (hb : t ≤ b) (f : I → ℝ) :
    walk C a b f = walk C a t (walk C t b f) := by
  induction b, hb using Nat.le_induction generalizing f with
  | base => rw [same]
  | succ b hb ih =>
    rw [next C (ha.trans hb),next C hb,ih]

structure Law (C : Chain I) (T : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  μ : Ω → ℝ
  x : ℕ → Ω → I
  positive : ∀ w, 0 ≤ μ w
  pair : ∀ a b, a ≤ b → b ≤ T → ∀ f g : I → ℝ,
    (∑ w, μ w * (f (x a w) * g (x b w))) = ∑ i, f i * walk C a b g i

attribute [instance] Law.finite

variable {C} {T : ℕ}
lemma marginal (L : Law C T) (a : ℕ) (ha : a ≤ T) (f : I → ℝ) :
    (∑ w, L.μ w * f (L.x a w)) = ∑ i, f i := by
  simpa only [same,one_mul] using L.pair a a le_rfl ha (fun _ => 1) f

def advance (L : Law C T) : Law C (T+1) where
  Ω := L.Ω × I
  μ q := L.μ q.1 * C.K T (L.x T q.1) q.2
  x a q := if a ≤ T then L.x a q.1 else q.2
  positive q := mul_nonneg (L.positive _) (C.positive _ _ _)
  pair := by
    intro a b ha hb f g
    rw [Fintype.sum_prod_type]
    by_cases h : b ≤ T
    · simp only [ite_eq_left (ha.trans h),ite_eq_left h]
      simp_rw [← sum_mul,← mul_sum,C.row,mul_one]
      exact L.pair a b ha h f g
    have e : b = T+1 := by omega
    subst b
    by_cases h' : a ≤ T
    · simp only [ite_eq_left h',ite_eq_right h,next C h']
      rw [← L.pair a T h' le_rfl f (step C T g)]
      refine sum_congr rfl fun w _ => ?_
      simp only [step,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · have e : a = T+1 := by omega
      subst a
      simp only [ite_eq_right h,same]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul,marginal L T le_rfl (fun j => C.K T j i),C.col,one_mul]

def histories (C : Chain I) : (T : ℕ) → Law C T
  | 0 => {Ω := I, μ := fun _ => 1, x := fun _ i => i, positive := fun _ => zero_le_one,
          pair := by
            intro a b ha hb f g
            have h : a = b := by omega
            subst a
            simp [same]}
  | t+1 => advance (histories C t)

variable [DecidableEq I]
def mark (i j : I) : ℝ := if i = j then 1 else 0
def command (L : Law C T) (t : ℕ) (f : I → ℝ) : EuclideanSpace ℝ L.Ω :=
  WithLp.toLp 2 (fun w => Real.sqrt (L.μ w) * f (L.x (min t T) w))
def rail (L : Law C T) (t : ℕ) (i : I) := command L t (mark i)

omit [DecidableEq I] in
theorem moments (L : Law C T) {a b : ℕ} (ha : a ≤ b) (f g : I → ℝ) :
    inner ℝ (command L a f) (command L b g) =
      ∑ i, f i * walk C (min a T) (min b T) g i := by
  rw [← L.pair _ _ (min_le_min_right T ha) (min_le_right _ _) f g,PiLp.inner_apply]
  refine sum_congr rfl fun w _ => ?_
  simp only [command,PiLp.toLp_apply,Real.inner_apply]
  conv_rhs => lhs; rw [← Real.sq_sqrt (L.positive w)]
  ring

lemma two_cuts (L : Law C T) {a b : ℕ} (ha : a ≤ b) (i j : I) :
    inner ℝ (rail L a i) (rail L b j) = walk C (min a T) (min b T) (mark j) i := by
  simp [rail,moments L ha,mark]

lemma by_rails (L : Law C T) (t : ℕ) (f : I → ℝ) :
    command L t f = ∑ i, f i • rail L t i := by
  ext w
  simp [WithLp.ofLp_sum,Finset.sum_apply,rail,command,mark,
    mul_ite,mul_comm]

theorem path_separation (L : Law C T) : separates (cut (rail L)) := by
  apply separates_of_product
  · intro a i j
    rw [two_cuts L le_rfl,same]
    simp [mark,eq_comm]
  · intro i a b hi ha l r
    have h := moments L hi (mark l) (walk C (min a T) (min b T) (mark r))
    rw [by_rails L a,inner_sum] at h
    simp only [rail] at *
    simp only [real_inner_smul_right] at h
    rw [moments L (le_trans hi ha.le),compose C (min_le_min_right T hi)
      (min_le_min_right T ha.le),← h]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_comm]
    exact congrArg _ (two_cuts L ha.le q r).symm

theorem full_cut (L : Law C T) (t : ℕ) (y : EuclideanSpace ℝ L.Ω) :
    y ∈ cut (rail L) t ↔ ∃ f : I → ℝ, y = command L t f := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact ⟨mark i,rfl⟩
    | zero => exact ⟨fun _ => 0,by ext; simp [command]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f,rfl⟩ := hx
      obtain ⟨g,rfl⟩ := hy
      exact ⟨f+g,by ext; simp [command,PiLp.add_apply,mul_add]⟩
    | smul c y _ h =>
      obtain ⟨f,rfl⟩ := h
      exact ⟨c • f,by ext; simp [command,PiLp.smul_apply]; ring⟩
  · rintro ⟨f,rfl⟩
    rw [by_rails]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))

omit [DecidableEq I] in
theorem path_cost (L : Law C T) (S : Finset ℕ) (f : ℕ → I → ℝ) :
    ‖∑ t ∈ S, command L t (f t)‖^2 =
      ∑ w, L.μ w * (∑ t ∈ S, f t (L.x (min t T) w))^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun w _ => ?_
  simp [WithLp.ofLp_sum,Finset.sum_apply,command,← mul_sum,Real.norm_eq_abs,
    mul_pow,Real.sq_sqrt (L.positive w)]
end
end PhotonicMesh.Rays
