import PhotonicMesh.PredictGap
import PhotonicMesh.LowerPack

/-! Concatenate the one-ended predictors using Markov orthogonality.
The final commands lie in the actual span of the chosen cut spaces. -/
namespace PhotonicMesh.Predict
open Finset Real Submodule PhotonicMesh.Screens PhotonicMesh.Pack
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {a b l n : ℕ} {S : Finset ℕ}

def served (V : ℕ → Submodule ℝ H) (S : Finset ℕ) (y : H) :=
  ∃ g : ℕ → H, (∀ t, g t ∈ V t) ∧ y = ∑ t ∈ S, g t

omit [FiniteDimensional ℝ H] in
lemma single {z : H} (ha : a ∈ S) (hz : z ∈ V a) : served V S z := by
  refine ⟨fun t => if t=a then z else 0,?_,by rw [sum_ite_eq',ite_eq_left ha]⟩
  intro t
  dsimp
  split
  next he => exact he.symm ▸ hz
  exact zero_mem _

omit [FiniteDimensional ℝ H] in
lemma join {x y : H} (hx : served V S x) (hy : served V S y) : served V S (x+y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨fun t => f t+g t,fun t => (V t).add_mem (hf t) (hg t),(sum_add_distrib).symm⟩

lemma best (W : Submodule ℝ H) (y : H) {z : H} (hz : z ∈ W) :
    ‖y-W.starProjection y‖^2 ≤ ‖y-z‖^2 := by
  have hh := (mem_orthogonal _ _).mp (W.sub_starProjection_mem_orthogonal y)
    _ (W.sub_mem (W.starProjection_apply_mem y) hz)
  have he : y-z = (W.starProjection y-z) + (y-W.starProjection y) := by abel
  rw [he,norm_add_sq_real,hh]
  linarith [sq_nonneg ‖W.starProjection y-z‖]

def step (V : ℕ → Submodule ℝ H) (f : ℕ → H) (S : Finset ℕ) (p : ℕ → ℝ) (a b : ℕ) :=
  ∃ z, served V S z ∧ (crop f a b - z) ∈ window V a b ∧
    (∀ i ≤ a, crop f a b - z ∈ (V i)ᗮ) ∧ ‖crop f a b - z‖^2 ≤ ∑ i ∈ Ico a b, p i

omit [FiniteDimensional ℝ H] in
lemma free {p : ℕ → ℝ} (he : served V S (crop f a b)) (hp : ∀ i ∈ Ico a b, 0 ≤ p i) :
    step V f S p a b := by
  refine ⟨_,he,?_⟩
  simp only [sub_self,zero_mem,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,true_and,implies_true]
  exact sum_nonneg hp

lemma forward (h : separates V) (hf : ∀ i, f i ∈ V i) (ha : a ∈ S) (hab : a ≤ b)
    {p : ℕ → ℝ} {z : H} (hz : z ∈ V a) (hc : ‖crop f a b-z‖^2 ≤ ∑ i ∈ Ico a b, p i) :
    step V f S p a b := by
  refine ⟨_,single ha ((V a).starProjection_apply_mem (crop f a b)),?_,?_,(best _ _ hz).trans hc⟩
  · exact (window V a b).sub_mem (sum_mem fun t ht => in_window (mem_Ico.mp ht).1
      (mem_Ico.mp ht).2.le (hf t)) (in_window le_rfl hab ((V a).starProjection_apply_mem _))
  intro i hi
  unfold crop
  rw [map_sum,← sum_sub_distrib]
  refine sum_mem fun t ht => ?_
  rcases (mem_Ico.mp ht).1.eq_or_lt with he|hlt
  · rw [he,starProjection_eq_self_iff.mpr (hf t),sub_self]; exact zero_mem _
  exact h a t hlt _ (hf t) i hi

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma paste (f : ℕ → H) (hl : l ≤ a) (ha : a ≤ b) :
    crop f l b = crop f l a + crop f a b :=
  (sum_Ico_consecutive f hl ha).symm

omit [FiniteDimensional ℝ H] in
theorem chain {p : ℕ → ℝ} (hs : ∀ j, l < j → j ≤ n →
    ∃ i, l ≤ i ∧ i < j ∧ step V f S p i j) (hl : l ≤ n) :
    ∃ z, served V S z ∧ crop f l n - z ∈ window V l n ∧
      ‖crop f l n - z‖^2 ≤ ∑ i ∈ Ico l n, p i := by
  induction n using Nat.strong_induction_on with
  | ind j ih =>
    rcases hl.eq_or_lt with he|hlt
    · subst j
      exact ⟨0,⟨fun _ => 0,fun _ => zero_mem _,by simp⟩,by simp [crop]⟩
    obtain ⟨i,hi,hij,z,hz,hm,ho,hcost⟩ := hs j hlt le_rfl
    obtain ⟨y,hy,hv,hb⟩ := ih i hij (fun t ht hu => hs t ht (hu.trans hij.le)) hi
    have he : crop f l j - (y+z) = crop f l i - y + (crop f i j - z) := by
      rw [paste f hi hij.le];abel
    have hp := (mem_orthogonal _ _).mp (perp_window (a:=l) (b:=i) (fun t _ ht => ho t ht)) _ hv
    refine ⟨y+z,join hy hz,?_⟩
    rw [he,norm_add_sq_real,hp,← sum_Ico_consecutive p hi hij.le]
    constructor
    · have ha : window V l i ≤ window V l j := iSup_le fun _ => iSup_le fun hu =>
        iSup_le fun hl' => in_window hu (hl'.trans hij.le)
      have hc : window V i j ≤ window V l j := iSup_le fun _ => iSup_le fun hu =>
        iSup_le fun hl' => in_window (hi.trans hu) hl'
      exact (window V l j).add_mem (ha hv) (hc hm)
    · linarith

end
end PhotonicMesh.Predict
