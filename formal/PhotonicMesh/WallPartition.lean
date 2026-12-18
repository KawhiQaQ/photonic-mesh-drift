import PhotonicMesh.FirstLast

/-! Eliminate the survival tail. Group all paths by first and last visits and
the two exterior rails, apply the all-duration inequality then sum back.
The gain is controlled by the unconditional second moment of the hit count. -/
namespace PhotonicMesh.Bridge
open Finset
noncomputable section

variable {Ω : Type*} {w : ℕ} {X : ℕ → Ω → ℕ}

def hits (w : ℕ) (X : ℕ → Ω → ℕ) (x : Ω) := (range w).filter (fun i => X i x = 0)
def fstHit (w : ℕ) (X : ℕ → Ω → ℕ) (x : Ω) :=
  if h : (hits w X x).Nonempty then (hits w X x).min' h else w
def lstHit (w : ℕ) (X : ℕ → Ω → ℕ) (x : Ω) :=
  if h : (hits w X x).Nonempty then (hits w X x).max' h else w
def tag (w : ℕ) (X : ℕ → Ω → ℕ) (x : Ω) :=
  (fstHit w X x,lstHit w X x,X 0 x,X w x)

def total (w : ℕ) (X : ℕ → Ω → ℕ) (x : Ω) := ∑ i ∈ range w, mark X i x

lemma bounds (x : Ω) (h : (hits w X x).Nonempty) :
    fstHit w X x ≤ lstHit w X x ∧ lstHit w X x < w := by
  rw [fstHit,lstHit,dite_eq_left h,dite_eq_left h]
  exact ⟨min'_le _ _ (max'_mem _ _),mem_range.mp (mem_filter.mp (max'_mem _ _)).1⟩

lemma first_iff {a : ℕ} (ha : a < w) (x : Ω) :
    fstHit w X x = a ↔ X a x = 0 ∧ ∀ t < a, X t x ≠ 0 := by
  constructor
  · intro he
    unfold fstHit at he
    split at he
    next hn =>
      subst a
      refine ⟨(mem_filter.mp (min'_mem _ hn)).2,fun t ht hz => ?_⟩
      exact (not_le.mpr ht) (min'_le (hits w X x) t (mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩))
    · omega
  · rintro ⟨hz,hl⟩
    have hm : a ∈ hits w X x := mem_filter.mpr ⟨mem_range.mpr ha,hz⟩
    have hn : (hits w X x).Nonempty := ⟨_,hm⟩
    rw [fstHit,dite_eq_left hn]
    exact le_antisymm (min'_le _ _ hm) (le_of_not_gt (fun ht =>
      hl _ ht (mem_filter.mp (min'_mem _ hn)).2))

lemma last_iff {b : ℕ} (hb : b < w) (x : Ω) :
    lstHit w X x = b ↔ X b x = 0 ∧ ∀ t, b < t → t < w → X t x ≠ 0 := by
  constructor
  · intro he
    unfold lstHit at he
    split at he
    next hn =>
      subst b
      refine ⟨(mem_filter.mp (max'_mem _ hn)).2,fun t ht hw hz => ?_⟩
      exact (not_le.mpr ht) (le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr hw,hz⟩))
    · omega
  · rintro ⟨hz,hl⟩
    have hm : b ∈ hits w X x := mem_filter.mpr ⟨mem_range.mpr hb,hz⟩
    have hn : (hits w X x).Nonempty := ⟨_,hm⟩
    rw [lstHit,dite_eq_left hn]
    have h' := mem_filter.mp (max'_mem _ hn)
    exact le_antisymm (le_of_not_gt (fun ht => hl _ ht (mem_range.mp h'.1) h'.2)) (le_max' _ _ hm)

lemma count_eq {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    (x : Ω) (ha' : fstHit w X x = a) (hb' : lstHit w X x = b) :
    total w X x = count (b-a) (fun i => mark X (a+i)) x := by
  have ha := (first_iff (by omega : a < w) x).mp ha'
  have hlast := (last_iff hb x).mp hb'
  unfold total count
  rw [show w = a + ((b-a+1) + (w-b-1)) by omega, sum_range_add,sum_range_add]
  have h0 : ∑ i ∈ range a, mark X i x = 0 :=
    sum_eq_zero (fun i hi => by simp [mark,ha.2 i (mem_range.mp hi)])
  rw [h0,zero_add]
  have h1 : ∑ i ∈ range (w-b-1), mark X (a+(b-a+1+i)) x = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp [mark, hlast.2 (a+(b-a+1+i)) (by omega) (by omega)]
  rw [h1,add_zero]

variable [Fintype Ω] {μ : Ω → ℝ}

lemma sum_group {ι : Type*} [DecidableEq ι] (key : Ω → ι)
    (F G : Ω → ℝ)
    (h : ∀ y, (∑ x with key x = key y, F x) ≤ ∑ x with key x = key y, G x) :
    ∑ x, F x ≤ ∑ x, G x := by
  have hm : ∀ i ∈ (univ : Finset Ω), key i ∈ univ.image key :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to hm F,← sum_fiberwise_of_maps_to hm G]
  apply sum_le_sum
  intro j hj
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  exact h y

theorem slice_floor (h : Wall w μ X) {a b : ℕ} (hab : a ≤ b) (hb : b < w)
    {A B : Ω → ℝ} (ha : past X a A) (hB : future X b B)
    (hn : ∀ x, 0 ≤ fiber μ A X a b B x)
    (f z : ℝ) (ε : Ω → ℝ) :
    let v := count (b-a) (fun t => mark X (a+t))
    ∑ x, fiber μ A X a b B x * (f^2 * (v x ^ 2 - 5*v x)) ≤
    ∑ x, fiber μ A X a b B x * (8*((f*v x-z+ε x)^2 + ε x ^ 2)) := by
  intro v
  by_cases hp : 0 < ∑ x, fiber μ A X a b B x
  · have hl := any_duration (fiber_law h hab hb ha hB hn hp) f z ε
    simp only [div_mul_eq_mul_div,← sum_div, ← add_div, ← mul_div_assoc] at hl
    have hh := (div_le_div_iff_of_pos_right hp).mp hl
    simp only [mul_left_comm (fiber _ _ _ _ _ _ _) (f^2),
      mul_left_comm (fiber _ _ _ _ _ _ _) 8,← mul_sum, mul_add, sum_add_distrib]
    rw [← mul_add]; exact hh
  · have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
      (le_antisymm (le_of_not_gt hp) (sum_nonneg fun i _ => hn i))
    simp [fun i => he i (mem_univ _)]



theorem partition_floor (h : Wall w μ X) (f : ℝ) (cmd : ℕ → ℕ → ℝ) (ε : Ω → ℝ) :
    let v := total w X
    (∑ x, μ x * (f^2 * (v x ^ 2 - 5*v x))) ≤
    ∑ x, if (hits w X x).Nonempty then
      μ x * (8*((f*v x - cmd (X 0 x) (X w x)+ε x)^2 + ε x ^ 2)) else 0 := by
  intro v
  apply sum_group (tag w X)
  intro y
  by_cases hy : (hits w X y).Nonempty
  · let a := fstHit w X y
    let b := lstHit w X y
    obtain ⟨hab,hb⟩ : a ≤ b ∧ b < w := bounds _ hy
    have ha : a < w := by omega
    let A (x : Ω) : ℝ := if fstHit w X x = a ∧ X 0 x = X 0 y then 1 else 0
    let B (x : Ω) : ℝ := if lstHit w X x = b ∧ X w x = X w y then 1 else 0
    have pa : past X a A := by
      intro x z he
      have h₀ : (∀ t < a, X t x ≠ 0) ↔ ∀ t < a, X t z ≠ 0 :=
        forall_congr' fun t => forall_congr' fun ht => by rw [he _ ht.le]
      simp only [A, first_iff ha,he 0 (by omega),he a le_rfl,h₀]
    have fb : future X b B := by
      intro x z he
      have h₀ : (∀ t, b < t → t < w → X t x ≠ 0) ↔ ∀ t, b < t → t < w → X t z ≠ 0 :=
        forall_congr' fun t => forall_congr' fun ht => by rw [he _ ht.le]
      have hl : lstHit w X x = b ↔ lstHit w X z = b := by
        rw [last_iff (X:=X) hb x,last_iff (X:=X) hb z,he b le_rfl,h₀]
      simp only [B,hl,he w hb.le]
    have eq (x) : fiber μ A X a b B x = if tag w X x = tag w X y then μ x else 0 := by
      unfold fiber
      by_cases hl : fstHit w X x = a ∧ X 0 x = X 0 y
      · by_cases hr : lstHit w X x = b ∧ X w x = X w y
        · have hk : tag w X x = tag w X y := by
            simp only [tag,hl.1,hr.1,hl.2,hr.2,a,b]
          simp [A,B,hl,hr,mark,((first_iff ha x).mp hl.1).1,
            ((last_iff hb x).mp hr.1).1,hk]
        · have hk : tag w X x ≠ tag w X y :=
            fun he => hr (by simp only [tag,Prod.mk.injEq] at he; exact ⟨he.2.1,he.2.2.2⟩)
          simp [B, hr, hk]
      · have hk : tag w X x ≠ tag w X y :=
          fun he => hl (by simp only [tag,Prod.mk.injEq] at he; exact ⟨he.1,he.2.2.1⟩)
        simp [A,hl,hk]
    have nn (x) : 0 ≤ fiber μ A X a b B x := by
      rw [eq]; split; exact h.positive x; exact le_rfl
    have hs := slice_floor h hab hb pa fb nn f (cmd (X 0 y) (X w y)) ε
    simp only [eq,ite_mul,zero_mul,← sum_filter] at hs
    apply le_trans _ (le_trans hs _)
    · apply le_of_eq
      refine sum_congr rfl fun x hx => ?_
      have ht := (mem_filter.mp hx).2
      simp only [tag,Prod.mk.injEq] at ht
      unfold v
      rw [count_eq hab hb x ht.1 ht.2.1]
    · apply le_of_eq
      refine sum_congr rfl fun x hx => ?_
      have ht := (mem_filter.mp hx).2
      simp only [tag,Prod.mk.injEq] at ht
      unfold v
      have hie : fstHit w X x = a := ht.1
      have hn : (hits w X x).Nonempty := by
        by_contra hn
        rw [fstHit,dite_eq_right hn] at hie
        omega
      rw [ite_eq_left hn,count_eq hab hb x ht.1 ht.2.1,ht.2.2.1,ht.2.2.2]
  · apply sum_le_sum
    intro x hx
    have ht := (mem_filter.mp hx).2
    simp only [tag,Prod.mk.injEq] at ht
    have h0 : fstHit w X x = w := ht.1.trans (by simp [fstHit,hy])
    have hv : v x = 0 := by
      apply sum_eq_zero
      intro i hi
      have hne : X i x ≠ 0 := by
        intro hi'
        have hn : (hits w X x).Nonempty := ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
        have := bounds _ hn
        omega
      simp [mark,hne]
    rw [hv]
    simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
    split
    · exact mul_nonneg (h.positive x) (by positivity)
    · exact le_rfl

end
end PhotonicMesh.Bridge
