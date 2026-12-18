import PhotonicMesh.WallWindow

/-! Freezing with one covariance coordinate. A unit vector at a test point
contracts the full residual. At the top bypass the coefficient is zero.
All other contributions in a window hitting the wall are close to one. -/
namespace PhotonicMesh.Bridge
open Finset Real
open scoped InnerProductSpace
noncomputable section

def closeToOne (K : ℕ → ℕ → ℝ) (w : ℕ) (N C : ℝ) :=
  ∀ t p : ℕ, t ≤ 2*w → p ≤ 3*w → |1-K t p| ≤ C*w/N

def r2 (t p : ℕ) : ℝ := (t:ℝ)^2+(p:ℝ)^2

lemma rsq {w t p : ℕ} (ht : t ≤ 2*w) (hp : p ≤ 3*w) : r2 t p ≤ 13*(w:ℝ)^2 := by
  have ht' : (t:ℝ) ≤ 2*w := by exact_mod_cast ht
  have hp' : (p:ℝ) ≤ 3*w := by exact_mod_cast hp
  unfold r2
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2,
    pow_le_pow_left₀ (Nat.cast_nonneg _) hp' 2]

lemma expo_close (w : ℕ) {N c : ℝ} (hn : 0 < N) (hc : 0 < c) :
    closeToOne (fun t p => exp (-(c*√(r2 t p)/N))) w N (4*c) := by
  intro t p ht hp
  have h : √(r2 t p) ≤ 4*w := by
    rw [sqrt_le_iff]; exact ⟨by positivity,by nlinarith [rsq ht hp]⟩
  have h' : c*√(r2 t p)/N ≤ 4*c*w/N := by
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))]
  linarith [add_one_le_exp (-(c*√(r2 t p)/N))]

lemma gauss_close {w : ℕ} {N c : ℝ} (hn : 0 < N) (hw : (w:ℝ) ≤ N) (hc : 0 < c) :
    closeToOne (fun t p => exp (-(c*r2 t p/N^2))) w N (13*c) := by
  intro t p ht hp
  have h : 0 ≤ c*r2 t p/N^2 := by unfold r2; positivity
  have h' : c*r2 t p/N^2 ≤ 13*c*w/N := by
    field_simp
    nlinarith [rsq ht hp, Nat.cast_nonneg (α:=ℝ) w]
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)))]
  linarith [add_one_le_exp (-(c*r2 t p/N^2))]

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ℕ} {X : ℕ → Ω → ℕ}

lemma near_wall (hl : ∀ i j, i ≤ j → j < w → ∀ x, X j x ≤ X i x + 2*(j-i) ∧
    X i x ≤ X j x + 2*(j-i)) {x : Ω} (hx : (hits w X x).Nonempty)
    (j : ℕ) (hj : j < w) : X j x ≤ 2*w := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨h,hz⟩ := mem_filter.mp hi
  have hi' := mem_range.mp h
  rcases le_total i j with hij|hji
  · have := (hl _ _ hij hj x).1; omega
  · have := (hl _ _ hji hi' x).2; omega

/-- The two entries of each pair of columns are the gate rewards before
the factor one half. A missing gate contributes the zero vector. -/
structure Strip (n w : ℕ) (X : ℕ → Ω → ℕ) (P Q : ℕ → Ω → E)
    (v : E) (K : ℕ → ℕ → ℝ) : Prop where
  wide : 2*w+2 ≤ n
  unit : ‖v‖ = 1
  localRail : ∀ i j, i ≤ j → j < w → ∀ x, X j x ≤ X i x + 2*(j-i) ∧ X i x ≤ X j x + 2*(j-i)
  bypass : ∀ j < w, ∀ x, X j x = 0 → P j x = 0
  defectGate : ∀ j < w, ∀ x, X j x ≠ 0 → X j x + 1 < n →
    ∃ p ≤ X j x + 1, inner ℝ v (P j x) = K (2*j) p
  fullGate : ∀ j < w, ∀ x, ∃ p ≤ X j x + 1, inner ℝ v (Q j x) = K (2*j+1) p

def reward (w : ℕ) (P Q : ℕ → Ω → E) (x : Ω) : E :=
  (1/2:ℝ) • ∑ j ∈ range w, (P j x + Q j x)

variable {P Q : ℕ → Ω → E} {n : ℕ} {v : E} {K : ℕ → ℕ → ℝ} {C : ℝ}

theorem freeze (s : Strip n w X P Q v K) (hk : closeToOne K w n C)
    (hc : 0 ≤ C) (hs : (w:ℝ)^2 ≤ n) (x : Ω) (hx : (hits w X x).Nonempty) :
    |(w:ℝ) - inner ℝ v (reward w P Q x) - total w X x/2| ≤ C := by
  have hn : 0 < (n:ℝ) := by have := s.wide; exact_mod_cast (show 0 < n by omega)
  have hh (j : ℕ) (hj : j ∈ range w) :
      |1 - (inner ℝ v (P j x) + inner ℝ v (Q j x))/2 - mark X j x/2| ≤ C*w/n := by
    have hj' := mem_range.mp hj
    have hnear := near_wall s.localRail hx j hj'
    obtain ⟨q,hq,he⟩ := s.fullGate j hj' x
    have hq' := hk (2*j+1) q (by omega) (by omega)
    rw [he]
    by_cases hzero : X j x = 0
    · rw [s.bypass j hj' x hzero,inner_zero_right,mark,ite_eq_left hzero]
      rw [abs_le] at *
      constructor <;> linarith
    · obtain ⟨p,hp,hp'⟩ := s.defectGate j hj' x hzero (by have := s.wide; omega)
      have hpp := hk (2*j) p (by omega) (by omega)
      rw [hp',mark,ite_eq_right hzero]
      rw [abs_le] at *
      constructor <;> linarith
  have he : (w:ℝ) - inner ℝ v (reward w P Q x) - total w X x/2 =
      ∑ j ∈ range w, (1 - (inner ℝ v (P j x) + inner ℝ v (Q j x))/2 - mark X j x/2) := by
    simp only [reward, total, inner_smul_right, inner_sum, inner_add_right,
      sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  rw [← mul_div_assoc,div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left hs hc]

variable [Fintype Ω] {μ : Ω → ℝ}

theorem local_wall (h : Wall w μ X) (s : Strip n w X P Q v K)
    (hk : closeToOne K w n C) (hc : 0 ≤ C) (hs : (w:ℝ)^2 ≤ n)
    (cmd : ℕ → ℕ → E) :
    (w:ℝ)*log (w+1) ≤ (7+32*C^2)*w +
      32 * avg μ (fun x => ‖reward w P Q x - cmd (X 0 x) (X w x)‖^2) := by
  let Y (x : Ω) := inner ℝ v (cmd (X 0 x) (X w x) - reward w P Q x)
  refine le_trans (window_floor h Y (fun i j => (w:ℝ) - inner ℝ v (cmd i j)) C ?_) ?_
  · intro x hx
    unfold Y
    rw [inner_sub_right]
    convert freeze s hk hc hs x hx using 2
    ring
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (h.positive x)
    have hh := abs_real_inner_le_norm v (cmd (X 0 x) (X w x) - reward w P Q x)
    rw [s.unit,one_mul,norm_sub_rev] at hh
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

end
end PhotonicMesh.Bridge
