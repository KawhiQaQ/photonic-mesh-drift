import PhotonicMesh.CutSpaces

/-! Packing genuine intervals into a mesh. No assumption of independent
fields across intervals. f t is a reward observable at cut t. -/
namespace PhotonicMesh.Pack
noncomputable section
open Submodule Finset PhotonicMesh.Screens
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def crop (f : ℕ → E) (a b : ℕ) := ∑ t ∈ Ico a b, f t

def residual (V : ℕ → Submodule ℝ E) (f : ℕ → E) (a b : ℕ) :=
  crop f a b - (V a ⊔ V b).starProjection (crop f a b)

def global (n : ℕ) (f g : ℕ → E) (S : Finset ℕ) :=
  ∑ t ∈ range n, f t - ∑ t ∈ S, g t

variable {V : ℕ → Submodule ℝ E} {f g : ℕ → E} {a b n : ℕ} {S : Finset ℕ}

lemma rmem (hf : ∀ i, f i ∈ V i) (hab : a ≤ b) : residual V f a b ∈ window V a b := by
  have hle : V a ⊔ V b ≤ window V a b :=
    sup_le (in_window le_rfl hab) (in_window hab le_rfl)
  exact (window V a b).sub_mem (sum_mem (fun t ht => (in_window (mem_Ico.mp ht).1
    (mem_Ico.mp ht).2.le) (hf t))) (hle ((V a ⊔ V b).starProjection_apply_mem _))

lemma out (h : separates V) (hf : ∀ i, f i ∈ V i) (hab : a ≤ b)
    {t : ℕ} (ht : t ≤ a ∨ b ≤ t) : residual V f a b ∈ (V t)ᗮ :=
  outside_window h ht (rmem hf hab) ((V a ⊔ V b).sub_starProjection_mem_orthogonal _)

lemma dual (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (hab : a ≤ b) (hb : b ≤ n) (hs : ∀ t ∈ S, t ≤ a ∨ b ≤ t) :
    inner ℝ (global n f g S) (residual V f a b) = ‖residual V f a b‖^2 := by
  let r := residual V f a b
  have hc : ∑ t ∈ S, inner ℝ (g t) r = 0 := sum_eq_zero fun t ht =>
    (mem_orthogonal _ _).mp (out h hf hab (hs t ht)) _ (hg t)
  have hy : inner ℝ (crop f a b) r = ∑ t ∈ range n, inner ℝ (f t) r := by
    rw [crop,sum_inner]
    refine sum_subset (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)) ?_
    intro t _ ht
    rw [mem_Ico] at ht
    exact (mem_orthogonal _ _).mp (out h hf hab (by omega : t ≤ a ∨ b ≤ t)) _ (hf t)
  have horth : inner ℝ ((V a ⊔ V b).starProjection (crop f a b)) r = 0 :=
    (mem_orthogonal _ _).mp ((V a ⊔ V b).sub_starProjection_mem_orthogonal _)
      _ ((V a ⊔ V b).starProjection_apply_mem _)
  change inner ℝ (global n f g S) r = ‖r‖^2
  rw [global,inner_sub_left,sum_inner,sum_inner,hc,← hy,sub_zero,← real_inner_self_eq_norm_sq]
  have he := congrArg (fun v => inner ℝ v r)
    (show r = crop f a b - (V a ⊔ V b).starProjection (crop f a b) by rfl)
  rw [inner_sub_left,horth,sub_zero] at he
  exact he.symm

theorem disjoint_lower (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (T : Finset ℕ) (a b : ℕ → ℕ) (hw : ∀ i ∈ T, a i ≤ b i ∧ b i ≤ n)
    (hs : ∀ i ∈ T, ∀ t ∈ S, t ≤ a i ∨ b i ≤ t)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    (∑ i ∈ T, ‖residual V f (a i) (b i)‖^2) ≤ ‖global n f g S‖^2 := by
  let R (i : ℕ) := residual V f (a i) (b i)
  let Y := global n f g S
  let Z := ∑ i ∈ T, R i
  have ha : inner ℝ Y Z = ∑ i ∈ T, ‖R i‖^2 := by
    unfold Z
    rw [inner_sum]
    exact sum_congr rfl fun i hi => dual h hf hg (hw i hi).1 (hw i hi).2 (hs i hi)
  have hb : ‖Z‖^2 = ∑ i ∈ T, ‖R i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold Z
    rw [inner_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_inner,sum_eq_single_of_mem i hi]
    · exact real_inner_self_eq_norm_sq _
    intro j hj hji
    have ho : R i ∈ (window V (a j) (b j))ᗮ := by
      apply perp_window
      intro t ht ht'
      have := hd i hi j hj hji.symm
      exact out h hf (hw i hi).1 (by omega)
    exact (mem_orthogonal _ _).mp ho _ (rmem hf (hw j hj).1)
  have hp := sq_nonneg ‖Y-Z‖
  rw [norm_sub_sq_real,ha,hb] at hp
  change (∑ i ∈ T, ‖R i‖^2) ≤ ‖Y‖^2
  linarith

def left (a d i : ℕ) := a + i*d
def keep (S : Finset ℕ) (a d M : ℕ) :=
  range M \ S.image (fun t => (t-a)/d)

lemma survivors (S : Finset ℕ) (a d M : ℕ) : M ≤ (keep S a d M).card + S.card := by
  let T := S.image (fun t => (t-a)/d)
  have hs : T.card ≤ S.card := card_image_le
  have hi : ((range M) ∩ T).card ≤ T.card := card_le_card inter_subset_right
  have he := card_sdiff_add_card_inter (range M) T
  rw [card_range] at he
  change M ≤ (range M \ T).card + S.card
  omega

theorem tiled_lower (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (S : Finset ℕ) {a d M : ℕ} (hd : 0 < d) (hend : a+M*d ≤ n) {L : ℝ}
    (hl : 0 ≤ L) (hw : ∀ i < M, L ≤ ‖residual V f (left a d i) (left a d i+d)‖^2) :
    ((M:ℝ)-S.card)*L ≤ ‖global n f g S‖^2 := by
  let T := keep S a d M
  have hem {i : ℕ} (hi : i ∈ T) : i < M := mem_range.mp (mem_sdiff.mp hi).1
  have hsep {i j : ℕ} (hij : i < j) : left a d i + d ≤ left a d j := by
    have := Nat.mul_le_mul_right d hij
    unfold left
    rw [Nat.succ_mul] at this
    omega
  have hsize : (M:ℝ) - S.card ≤ T.card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast survivors S a d M
  apply (mul_le_mul_of_nonneg_right hsize hl).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (s:=T) (fun i hi => hw i (hem hi))).trans ?_
  refine disjoint_lower h hf hg T (left a d) (fun i => left a d i+d) ?_ ?_ ?_
  · intro i hi
    have hle := hsep (hem hi)
    unfold left at *
    exact ⟨by omega,by omega⟩
  · intro i hi t ht
    by_contra hc
    unfold left at hc
    have he : (t-a)/d = i := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,one_mul]; omega
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨t,ht,he⟩)
  · intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with he|he
    · exact Or.inl (hsep he)
    · exact Or.inr (hsep he)

end
end PhotonicMesh.Pack
