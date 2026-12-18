import Mathlib

/-! The gain obtained by adjoining a full cut depends only on the last selected
cut. The Markov hypothesis is stated on cut spaces, independently of the target. -/
namespace PhotonicMesh.Screens
noncomputable section
open Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def innovation (A B : Submodule ℝ E) : Submodule ℝ E :=
  B.map (LinearMap.id - A.starProjection.toLinearMap)

theorem gain_step (W A B : Submodule ℝ E) (ha : A ≤ W)
    (markov : ∀ v ∈ B, v - A.starProjection v ∈ Wᗮ) (y : E) :
    ‖(W ⊔ B).starProjection y‖^2 =
    ‖W.starProjection y‖^2 + ‖(innovation A B).starProjection y‖^2 := by
  let V := innovation A B
  have hv : V ≤ Wᗮ := by
    intro z hz
    obtain ⟨v,hb,rfl⟩ := mem_map.mp hz
    exact markov v hb
  have heq : W ⊔ B = W ⊔ V := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      intro v hb
      exact mem_sup.mpr ⟨_, ha (A.starProjection_apply_mem v), v - A.starProjection v,
        mem_map.mpr ⟨v,hb,rfl⟩, by abel⟩
    · refine sup_le le_sup_left ?_
      intro z hz
      obtain ⟨v,hb,rfl⟩ := mem_map.mp hz
      exact mem_sup.mpr ⟨_, W.neg_mem (ha (A.starProjection_apply_mem v)), v,hb,
        show -A.starProjection v + v = v - A.starProjection v by abel⟩
  have hperp (w : E) (hw : w ∈ W) (v : E) (h : v ∈ V) :
      inner ℝ w v = 0 := (mem_orthogonal _ _).mp (hv h) w hw
  have hp : (W ⊔ V).starProjection y = W.starProjection y + V.starProjection y := by
    refine eq_starProjection_of_mem_orthogonal
      (mem_sup.mpr ⟨_, W.starProjection_apply_mem y, _, V.starProjection_apply_mem y, rfl⟩) ?_
    rw [mem_orthogonal]
    intro z hz
    obtain ⟨w, hw, v, hv', rfl⟩ := mem_sup.mp hz
    have hw₁ := (mem_orthogonal _ _).mp (W.sub_starProjection_mem_orthogonal y) w hw
    have hv₁ := (mem_orthogonal _ _).mp (V.sub_starProjection_mem_orthogonal y) v hv'
    have hw₂ := hperp w hw _ (V.starProjection_apply_mem y)
    have hv₂ := hperp _ (W.starProjection_apply_mem y) v hv'
    rw [real_inner_comm] at hv₂
    simp only [inner_add_left, inner_sub_right, inner_add_right] at *
    linarith
  have hproj : (W ⊔ B).starProjection y = (W ⊔ V).starProjection y :=
    congrArg (fun S : Submodule ℝ E => S.starProjection y) heq
  rw [hproj, hp]
  simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr
    (hperp _ (W.starProjection_apply_mem y) _ (V.starProjection_apply_mem y))

def spanCuts (V : ℕ → Submodule ℝ E) (a : ℕ) (tail : List ℕ) :=
  tail.foldl (fun W b => W ⊔ V b) (V a)

def gainsFrom (V : ℕ → Submodule ℝ E) (y : E) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | a, b :: bs => ‖(innovation (V a) (V b)).starProjection y‖^2 + gainsFrom V y b bs

/-- Projection of every later cut onto earlier cut spaces factors through the
last cut. Under path transport this is the kernel product P_ij P_jk = P_ik. -/
def separates (V : ℕ → Submodule ℝ E) :=
  ∀ a b, a < b → ∀ v ∈ V b, ∀ i ≤ a, v - (V a).starProjection v ∈ (V i)ᗮ

theorem chain_score (V : ℕ → Submodule ℝ E) (h : separates V) (y : E)
    (a : ℕ) (tail : List ℕ) (hs : (a :: tail).Pairwise (· < ·)) :
    ‖(spanCuts V a tail).starProjection y‖^2 =
    ‖(V a).starProjection y‖^2 + gainsFrom V y a tail := by
  suffices hgen : ∀ W : Submodule ℝ E, V a ≤ W → W ≤ ⨆ i ≤ a, V i →
      ‖(tail.foldl (fun S b => S ⊔ V b) W).starProjection y‖^2 =
      ‖W.starProjection y‖^2 + gainsFrom V y a tail from
    hgen _ le_rfl (le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl))
  induction tail generalizing a with
  | nil => intros; simp [gainsFrom]
  | cons b bs ih =>
    intro W hsub hup
    obtain ⟨hab, hbs⟩ := List.pairwise_cons.mp hs
    have hlt : a < b := hab b (by simp)
    have hprev : W ≤ ⨆ i ≤ b, V i := hup.trans (iSup_le fun i => iSup_le fun hl =>
      le_iSup_of_le i (le_iSup_of_le (hl.trans hlt.le) le_rfl))
    have hm : ∀ v ∈ V b, v - (V a).starProjection v ∈ Wᗮ := by
      intro v hv
      have hh : W ≤ (ℝ ∙ (v - (V a).starProjection v))ᗮ := by
        refine hup.trans (iSup_le fun i => iSup_le fun hi => ?_)
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact (mem_orthogonal _ _).mp (h a b hlt v hv i hi) w hw
      rw [mem_orthogonal]
      intro w hw
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hh hw)
    rw [List.foldl_cons, ih b hbs _ le_sup_right (sup_le hprev
      (le_iSup_of_le b (le_iSup_of_le le_rfl le_rfl))), gain_step _ _ _ hsub hm, gainsFrom,
      add_assoc]

/-- The four paths with one turn at different columns form a rectangle in
endpoint space. Two full screens drop out of this contrast identically. -/
theorem rectangle_bound (a b c d x₀ x₁ y₀ y₁ : ℝ) :
    (a-b-c+d)^2 ≤ 4 * ((a-x₀-y₀)^2 + (b-x₀-y₁)^2 + (c-x₁-y₀)^2 + (d-x₁-y₁)^2) := by
  let A := a-x₀-y₀
  let B := b-x₀-y₁
  let C := c-x₁-y₀
  let D := d-x₁-y₁
  have he : a-b-c+d = A-B-C+D := by unfold A B C D; ring
  rw [he]
  change _ ≤ 4 * (A^2+B^2+C^2+D^2)
  nlinarith [sq_nonneg (A+B), sq_nonneg (C+D), sq_nonneg (A-B+C-D)]

end
end PhotonicMesh.Screens
