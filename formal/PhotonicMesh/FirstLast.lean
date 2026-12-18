import PhotonicMesh.BridgeUniform
import PhotonicMesh.BoundaryTransport

/-! Condition on a first and a last visit. We use the Markov property
only at the selected wall. μ has mass one per rail (total mass N). -/
namespace PhotonicMesh.Bridge
open Finset
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def mark (X : ℕ → Ω → ℕ) (i : ℕ) (x : Ω) : ℝ := if X i x = 0 then 1 else 0
def past (X : ℕ → Ω → ℕ) (i : ℕ) (A : Ω → ℝ) : Prop :=
  ∀ x y, (∀ j ≤ i, X j x = X j y) → A x = A y
def future (X : ℕ → Ω → ℕ) (i : ℕ) (B : Ω → ℝ) : Prop :=
  ∀ x y, (∀ j ≥ i, X j x = X j y) → B x = B y

def avg (μ F : Ω → ℝ) := ∑ x, μ x * F x

/-- Standard Markov factorization given a wall visit, with the unconditioned
two-time probabilities computed by the physical boundary sweep. -/
structure Wall (w : ℕ) (μ : Ω → ℝ) (X : ℕ → Ω → ℕ) : Prop where
  positive : ∀ x, 0 ≤ μ x
  marginal : ∀ i < w, avg μ (mark X i) = 1
  returns : ∀ i j, i ≤ j → j < w → avg μ (fun x => mark X i x * mark X j x) = p (j-i)
  split : ∀ i < w, ∀ A B, past X i A → future X i B →
    avg μ (fun x => A x * mark X i x * B x) =
    avg μ (fun x => A x * mark X i x) * avg μ (fun x => mark X i x * B x)

lemma timed_returns {m a w : ℕ} (h : a+w ≤ m) {i j : ℕ} (hi : i ≤ j) (hj : j < w) :
    (wallRay m (a+i) false (2*(j-i)) 0 : ℝ) = p (j-i) := by
  rw [wall_return false (by omega)]
  unfold p
  push_cast
  rfl

variable {w : ℕ} {μ : Ω → ℝ} {X : ℕ → Ω → ℕ}

lemma hop (h : Wall w μ X) {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    {A : Ω → ℝ} (ha : past X a A) :
    avg μ (fun x => A x * mark X a x * mark X b x) =
    avg μ (fun x => A x * mark X a x) * p (b-a) := by
  have hf : future X a (mark X b) := by
    intro x y e
    simp [mark,e _ hab]
  rw [h.split a (by omega) A (mark X b) ha hf, h.returns a b hab hb]

omit [Fintype Ω] in
lemma extend_past {a b : ℕ} (hab : a ≤ b) {A : Ω → ℝ} (ha : past X a A) :
    past X b (fun x => A x * mark X a x) := by
  intro x y e
  dsimp only
  rw [ha x y (fun t ht => e _ (ht.trans hab))]
  simp [mark,e _ hab]

def fiber (μ A : Ω → ℝ) (X : ℕ → Ω → ℕ) (a b : ℕ) (B : Ω → ℝ) (x : Ω) :=
  μ x * (A x * mark X a x * mark X b x * B x)

theorem fiber_mass (h : Wall w μ X) {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    {A B : Ω → ℝ} (ha : past X a A) (hB : future X b B) :
    (∑ x, fiber μ A X a b B x) =
    avg μ (fun x => A x * mark X a x) * p (b-a) * avg μ (fun x => mark X b x * B x) := by
  unfold fiber
  change avg μ _ = _
  rw [h.split b hb _ _ (extend_past hab ha) hB,hop h hab hb ha]

theorem fiber_pair (h : Wall w μ X) {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    {A B : Ω → ℝ} (ha : past X a A) (hB : future X b B)
    {i j : ℕ} (hi : i ≤ b-a) (hj : j ≤ i) :
    (∑ x, fiber μ A X a b B x * (mark X (a+j) x * mark X (a+i) x)) =
    (∑ x, fiber μ A X a b B x) * (p j * p (i-j) * p (b-a-i) / p (b-a)) := by
  have hj' := extend_past (show a ≤ a+j by omega) ha
  have hi' := extend_past (show a+j ≤ a+i by omega) hj'
  have hb' := extend_past (show a+i ≤ b by omega) hi'
  rw [fiber_mass h hab hb ha hB]
  calc
    _ = avg μ (fun x => A x * mark X a x * mark X (a+j) x *
        mark X (a+i) x * mark X b x * B x) := by
          unfold avg fiber
          exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [h.split b hb _ _ hb' hB,hop h (by omega) hb hi',
        hop h (by omega) (by omega) hj',hop h (by omega) (by omega) ha,
        show b-(a+i)=b-a-i by omega,Nat.add_sub_add_left,Nat.add_sub_cancel_left]
      have := pp (b-a)
      field_simp

/-- The entire bridge law, including both visits at zero duration. -/
theorem fiber_law (h : Wall w μ X) {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    {A B : Ω → ℝ} (ha : past X a A) (hB : future X b B)
    (hn : ∀ x, 0 ≤ fiber μ A X a b B x)
    (hp : 0 < ∑ x, fiber μ A X a b B x) :
    Law (b-a) (fun x => fiber μ A X a b B x / ∑ y, fiber μ A X a b B y)
      (fun t => mark X (a+t)) := by
  refine ⟨fun x => div_nonneg (hn x) hp.le,?_,?_,?_⟩
  · rw [← sum_div, div_self hp.ne']
  · intro i _ x; unfold mark; split <;> norm_num
  · intro i hi j hj
    simp only [div_mul_eq_mul_div,← sum_div]
    rw [fiber_pair h hab hb ha hB hi hj,mul_div_cancel_left₀ _ hp.ne']

end
end PhotonicMesh.Bridge
