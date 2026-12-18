import PhotonicMesh.Bellman

/-! Full-screen spaces from normalized rail indicators. All statements are
path-space Hilbert identities for one realized field, including fields shared
between separated segments. -/
namespace PhotonicMesh.Screens
open Submodule Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cut (e : ℕ → ι → E) (j : ℕ) := span ℝ (Set.range (e j))

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma cut_perp (e : ℕ → ι → E) (j : ℕ) (w : E) (h : ∀ i, inner ℝ (e j i) w = 0) :
    w ∈ (cut e j)ᗮ := by
  have le : cut e j ≤ (ℝ ∙ w)ᗮ := by
    rw [cut,span_le]
    rintro _ ⟨i,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (h i)
  rw [mem_orthogonal]
  exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (le hx)

/-- The mesh supplies these two equalities. A cut has uniform marginals and
cross-cut Gram entries are products of column transitions. -/
theorem separates_of_product (e : ℕ → ι → E)
    (unit : ∀ a i j, inner ℝ (e a i) (e a j) = if i = j then 1 else 0)
    (product : ∀ i a b, i ≤ a → a < b → ∀ l r,
      inner ℝ (e i l) (e b r) =
        ∑ q, inner ℝ (e i l) (e a q) * inner ℝ (e a q) (e b r)) :
    separates (cut e) := by
  intro a b hab v hv i hia
  let R := LinearMap.id - (cut e a).starProjection.toLinearMap
  have hl : cut e b ≤ (cut e i)ᗮ.comap R := by
    rw [cut, span_le]
    rintro _ ⟨r,rfl⟩
    change e b r - (cut e a).starProjection (e b r) ∈ (cut e i)ᗮ
    let v₀ := ∑ q, inner ℝ (e a q) (e b r) • e a q
    have hproj : (cut e a).starProjection (e b r) = v₀ := by
      refine eq_starProjection_of_mem_orthogonal (sum_mem fun q _ =>
        (cut e a).smul_mem _ (subset_span (Set.mem_range_self _))) ?_
      apply cut_perp
      intro l
      simp [v₀,inner_sub_right,inner_sum,inner_smul_right,unit]
    rw [hproj]
    apply cut_perp
    intro l
    rw [inner_sub_right,sub_eq_zero,product i a b hia hab l r]
    unfold v₀
    rw [inner_sum]
    exact sum_congr rfl fun _ _ => by rw [inner_smul_right,mul_comm]
  exact hl hv

variable {V : ℕ → Submodule ℝ E}

def window (V : ℕ → Submodule ℝ E) (a b : ℕ) :=
  ⨆ i, ⨆ (_ : a ≤ i), ⨆ (_ : i ≤ b), V i

omit [FiniteDimensional ℝ E] in
lemma in_window {a b i : ℕ} (h : a ≤ i) (h' : i ≤ b) : V i ≤ window V a b :=
  le_iSup_of_le i (le_iSup_of_le h (le_iSup_of_le h' le_rfl))

omit [FiniteDimensional ℝ E] in
lemma perp_window {a b : ℕ} {w : E} (h : ∀ i, a ≤ i → i ≤ b → w ∈ (V i)ᗮ) :
    w ∈ (window V a b)ᗮ := by
  have hs : window V a b ≤ (ℝ ∙ w)ᗮ := by
    refine iSup_le fun i => iSup_le fun ha => iSup_le fun hb => ?_
    exact fun v hv => mem_orthogonal_singleton_iff_inner_left.mpr
      ((mem_orthogonal _ _).mp (h i ha hb) v hv)
  rw [mem_orthogonal]
  exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (hs hx)

lemma reverse_sep (h : separates V) {i a j : ℕ} (hi : i ≤ a) (hj : a ≤ j)
    {v : E} (hv : v ∈ V i) : v - (V a).starProjection v ∈ (V j)ᗮ := by
  rcases hj.eq_or_lt with rfl|hlt
  · exact (V _).sub_starProjection_mem_orthogonal v
  rw [mem_orthogonal]
  intro w hw
  have h1 := (mem_orthogonal _ _).mp (h a j hlt w hw i hi) v hv
  have h2 := (mem_orthogonal _ _).mp ((V a).sub_starProjection_mem_orthogonal w)
    _ ((V a).starProjection_apply_mem v)
  have h3 := (mem_orthogonal _ _).mp ((V a).sub_starProjection_mem_orthogonal v)
    _ ((V a).starProjection_apply_mem w)
  rw [real_inner_comm] at h1 h2
  simp only [inner_sub_left,inner_sub_right] at *
  linarith [real_inner_comm ((V a).starProjection w) ((V a).starProjection v)]

/-- Removing both endpoint projections kills correlation with every cut
outside a time window. No conditional independence of drift fields is used. -/
theorem outside_window (h : separates V) {a b i : ℕ} (hi : i ≤ a ∨ b ≤ i)
    {r : E} (hr : r ∈ window V a b) (ho : r ∈ (V a ⊔ V b)ᗮ) :
    r ∈ (V i)ᗮ := by
  rw [mem_orthogonal]
  intro w hw
  have aux (t : ℕ) (ht : V t ≤ V a ⊔ V b)
      (hp : w - (V t).starProjection w ∈ (window V a b)ᗮ) : inner ℝ w r = 0 := by
    have h₁ := (mem_orthogonal _ _).mp hp r hr
    have h₂ := (mem_orthogonal _ _).mp ho _ (ht ((V t).starProjection_apply_mem w))
    rw [real_inner_comm,inner_sub_left] at h₁
    linarith
  rcases hi with l|u
  · exact aux a le_sup_left (perp_window fun _ hj _ => reverse_sep h l hj hw)
  · apply aux b le_sup_right
    apply perp_window
    intro j _ hj
    rcases u.eq_or_lt with rfl|hlt
    · rw [Submodule.starProjection_eq_self_iff.mpr hw, sub_self]
      exact zero_mem _
    · exact h b i hlt w hw j hj


def endpoints (V : ℕ → Submodule ℝ E) (a b : ι → ℕ) :=
  ⨆ i, V (a i) ⊔ V (b i)

omit [DecidableEq ι] in
/-- The exact endpoint-projected risk adds over any collection of disjoint
segments. Interior rewards may be arbitrary linear combinations of the cut
indicators in their own segment. Segments can touch at a cut. -/
theorem segment_sum (h : separates V) (a b : ι → ℕ) (hab : ∀ i, a i ≤ b i)
    (disjoint : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (Y : ι → E) (hy : ∀ i, Y i ∈ window V (a i) (b i)) :
    ‖(∑ i, Y i) - (endpoints V a b).starProjection (∑ i, Y i)‖^2 =
      ∑ i, ‖Y i - (V (a i) ⊔ V (b i)).starProjection (Y i)‖^2 := by
  classical
  let W := endpoints V a b
  let A (i) := V (a i) ⊔ V (b i)
  let Z (i) := (A i).starProjection (Y i)
  let R (i) := Y i - Z i
  have hz (i) : Z i ∈ A i := (A i).starProjection_apply_mem _
  have hR (i) : R i ∈ window V (a i) (b i) := by
    have ha : A i ≤ window V (a i) (b i) :=
      sup_le (in_window le_rfl (hab i)) (in_window (hab i) le_rfl)
    exact (window V _ _).sub_mem (hy i) (ha (hz i))
  have hperp (i) : R i ∈ (A i)ᗮ := (A i).sub_starProjection_mem_orthogonal _
  have hdiff (i j) (hne : i ≠ j) : R i ∈ (window V (a j) (b j))ᗮ := by
    apply perp_window
    intro t ht th
    exact outside_window h (by have := disjoint i j hne; omega) (hR i) (hperp i)
  have hp (i j) : R i ∈ (A j)ᗮ := by
    by_cases he : i = j
    · subst i; exact hperp _
    have ha : A j ≤ window V (a j) (b j) :=
      sup_le (in_window le_rfl (hab j)) (in_window (hab j) le_rfl)
    exact orthogonal_le ha (hdiff i j he)
  have pr : W.starProjection (∑ i, Y i) = ∑ i, Z i := by
    refine eq_starProjection_of_mem_orthogonal (sum_mem fun i _ =>
      (show A i ≤ W from le_iSup A i) (hz i)) ?_
    rw [← sum_sub_distrib]
    apply sum_mem
    intro i _
    have le : W ≤ (ℝ ∙ R i)ᗮ := by
      refine iSup_le fun j => ?_
      exact fun v hv => mem_orthogonal_singleton_iff_inner_left.mpr
        ((mem_orthogonal _ _).mp (hp i j) v hv)
    rw [mem_orthogonal]
    exact fun _ hw => mem_orthogonal_singleton_iff_inner_left.mp (le hw)
  change ‖(∑ i, Y i) - W.starProjection (∑ i, Y i)‖^2 = ∑ i, ‖R i‖^2
  rw [pr,← sum_sub_distrib,← real_inner_self_eq_norm_sq,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  change inner ℝ (∑ j, R j) (R i) = _
  rw [sum_inner, sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · exact fun j _ hji => (mem_orthogonal _ _).mp (hdiff i j (Ne.symm hji)) _ (hR j)
  · simp

end
end PhotonicMesh.Screens
