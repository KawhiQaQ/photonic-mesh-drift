import Mathlib

/-! Pathwise calibration for the even Clements brick wall. A full screen at cut
t can apply an arbitrary scalar function of the mode at time t. -/
namespace PhotonicMesh.Screens
open Finset
noncomputable section

def block (c i : ℕ) := (i + 1 - c%2)/2

def allowed (n : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ i ≤ n, x i < n) ∧ ∀ c < n, block c (x c) = block c (x (c+1))

def physical (m : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ c < 2*m, c%2 = 0 → f c 0 = 0 ∧ f c m = 0

def covers (n : ℕ) (S : Finset ℕ) := ∀ c < n, c ∈ S ∨ c+1 ∈ S

def corrects (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ f, physical m f → ∃ (cmd : ℕ → ℕ → ℝ) (z : ℝ),
    ∀ x, allowed (2*m) x →
      (∑ c ∈ range (2*m), f c (block c (x c))) + (∑ t ∈ S, cmd t (x t)) = z

/-- The same command also cancels finite common phases before exponentiation. -/
theorem cover_sufficient (m : ℕ) (S : Finset ℕ) (h : covers (2*m) S) :
    corrects m S := by
  intro f _
  let pick (c : ℕ) := if c ∈ S then c else c+1
  refine ⟨fun t i => -∑ c ∈ range (2*m), if t = pick c then f c (block c i) else 0,
          0, ?_⟩
  intro x hx
  rw [sum_neg_distrib, sum_comm (s:=S), ← sub_eq_add_neg, sub_eq_zero]
  apply sum_congr rfl
  intro c hc
  have hc' := mem_range.mp hc
  have hp : pick c ∈ S := by
    unfold pick
    split
    · assumption
    · exact (h c hc').resolve_left (by assumption)
  rw [sum_ite_eq' S, ite_eq_left hp]
  unfold pick
  split
  · rfl
  · rw [hx.2 c hc']

private def excursion (c t : ℕ) := if t = c ∨ t = c+1 then c%2+1 else c%2

private lemma excursion_ok {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    allowed (2*m) (excursion c) := by
  constructor
  · intro i _
    unfold excursion
    split <;> omega
  · intro t _
    unfold excursion block
    split_ifs <;> omega

/-- Two supported paths agree at every selected cut and disagree on a single
active gate in the uncovered column. Even nonlinear dependence on f cannot help. -/
theorem cover_necessary {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) (h : corrects m S) :
    covers (2*m) S := by
  intro c hc
  by_contra missed
  let f (t j : ℕ) : ℝ := if t = c ∧ j = 1 then 1 else 0
  have hf : physical m f := by
    intro t _ _
    simp [f, show m ≠ 1 by omega]
  obtain ⟨cmd, z, hcmd⟩ := h f hf
  have a := hcmd (fun _ => c%2) ⟨fun _ _ => by dsimp; omega, fun _ _ => rfl⟩
  have b := hcmd (excursion c) (excursion_ok hm c)
  have eq : ∑ t ∈ S, cmd t (excursion c t) = ∑ t ∈ S, cmd t (c%2) := by
    refine sum_congr rfl ?_
    intro i hi
    have hne : ¬(i = c ∨ i = c+1) := by
      rintro (rfl|rfl)
      · exact missed (.inl hi)
      · exact missed (.inr hi)
    simp [excursion, hne]
  rw [eq] at b
  have hit (x : ℕ → ℕ) :
      ∑ t ∈ range (2*m), f t (block t (x t)) = f c (block c (x c)) := by
    apply sum_eq_single c
    · intro i _ hne; simp [f, hne]
    · intro habs; exact (habs (mem_range.mpr hc)).elim
  rw [hit (fun _ => c%2)] at a
  rw [hit] at b
  have hb : block c (excursion c c) = 1 := by
    simp only [excursion, true_or, ↓reduceIte, block]
    omega
  have ha : block c (c%2) = 0 := by unfold block; omega
  simp only [hb, ha, f, and_self, ↓reduceIte, Nat.zero_ne_one, and_false] at a b
  linarith

theorem exact_iff_cover {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) :
    corrects m S ↔ covers (2*m) S :=
  ⟨cover_necessary hm S, cover_sufficient m S⟩

def staggered (m : ℕ) := (range m).image (fun j => 2*j+1)

lemma in_staggered (m t : ℕ) : t ∈ staggered m ↔ t < 2*m ∧ t%2 = 1 := by
  simp only [staggered, mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · intro h
    exact ⟨t/2, by omega, by omega⟩

theorem cover_card (m : ℕ) (S : Finset ℕ) (h : covers (2*m) S) :
    m ≤ S.card ∧ (S.card = m → S = staggered m) := by
  induction m generalizing S with
  | zero =>
    simp only [staggered, range_zero, image_empty, Nat.zero_le, true_and]
    exact card_eq_zero.mp
  | succ m ih =>
    obtain ⟨t, ht, hmem⟩ : ∃ t, (t = 2*m+1 ∨ t = 2*m+2) ∧ t ∈ S := by
      rcases h (2*m+1) (by omega) with h₁|h₂
      · exact ⟨_, Or.inl rfl, h₁⟩
      · exact ⟨_, Or.inr rfl, h₂⟩
    have hp : covers (2*m) (S.erase t) := by
      intro c hc
      simp only [mem_erase]
      rcases h c (by omega) with h₁|h₂
      · exact Or.inl ⟨by omega, h₁⟩
      · exact Or.inr ⟨by omega, h₂⟩
    obtain ⟨hl, he⟩ := ih _ hp
    have hcard := card_erase_add_one hmem
    constructor
    · omega
    · intro hopt
      have hprev := he (by omega)
      have hs : S = insert t (staggered m) := by rw [← hprev, insert_erase hmem]
      have hlast := h (2*m) (by omega)
      rw [hs] at hlast
      simp only [mem_insert, in_staggered] at hlast
      have ht' : t = 2*m+1 := by omega
      rw [hs, ht']
      ext j
      rw [mem_insert, in_staggered, in_staggered]
      omega

theorem unique_minimum {m : ℕ} (hm : 2 ≤ m) :
    corrects m (staggered m) ∧ (staggered m).card = m ∧
    ∀ S, corrects m S → m ≤ S.card ∧ (S.card = m → S = staggered m) := by
  refine ⟨cover_sufficient _ _ ?_, ?_, fun S h => cover_card m S (cover_necessary hm S h)⟩
  · intro c hc
    rw [in_staggered, in_staggered]
    omega
  · rw [staggered, card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]

end
end PhotonicMesh.Screens
