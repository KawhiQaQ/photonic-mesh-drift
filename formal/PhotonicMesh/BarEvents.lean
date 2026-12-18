import PhotonicMesh.BarCost
/-! A first departure from the deterministic ray must contain a bar.
Near a transverse wall we instead charge the starting rail once. -/
namespace PhotonicMesh.Predict
open Finset Real
noncomputable section
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {n d a b : ℕ}
def mass (μ : Ω → ℝ) (T : Finset Ω) := ∑ x ∈ T, μ x

lemma cover {T : Finset Ω} {I : Finset ℕ} (pos : ∀ x, 0 ≤ μ x)
    (f : ℕ → Finset Ω) (g : ℕ → ℝ)
    (hc : ∀ x ∈ T, ∃ i ∈ I, x ∈ f i) (hb : ∀ i ∈ I, mass μ (f i) ≤ g i) :
    mass μ T ≤ ∑ i ∈ I, g i := by
  classical
  refine le_trans ?_ (sum_le_sum hb)
  unfold mass
  have he (s : Finset Ω) : ∑ x ∈ s, μ x = ∑ x, (if x ∈ s then μ x else 0) := by
    rw [← sum_filter]; simp
  simp_rw [he]
  rw [sum_comm (s:=I)]
  refine sum_le_sum fun x _ => ?_
  have hn (i : ℕ) (_ : i ∈ I) : 0 ≤ if x ∈ f i then μ x else 0 := by
    split;exact pos _;exact le_rfl
  split
  next hx =>
    obtain ⟨i,hi,hx'⟩ := hc x hx
    simpa only [ite_eq_left hx'] using single_le_sum hn hi
  exact sum_nonneg hn

/-- B t p collects rays having a bar at gate (t,p), empty for absent
gates. X is the known endpoint, either the left or right endpoint. -/
structure Rays (n a b : ℕ) (μ : Ω → ℝ) (X : Ω → ℕ)
    (B : ℕ → ℕ → Finset Ω) : Prop where
  pos : ∀ x, 0 ≤ μ x
  total : mass μ univ = n
  rangeX : ∀ x, X x < n
  marginal : ∀ i, mass μ (univ.filter (fun x => X x = i)) ≤ 1
  stay : ∀ t ∈ Ico a b, ∀ p < n, mass μ (B t p) ≤ 2/(1+(clementsK n p t:ℝ))
  speed : ∀ t ∈ Ico a b, ∀ p < n, ∀ x ∈ B t p,
    X x ≤ p+(b-a)+1 ∧ p ≤ X x+(b-a)+1

variable {X : Ω → ℕ} {B : ℕ → ℕ → Finset Ω} {T : Finset Ω}

def turns (B : ℕ → ℕ → Finset Ω) (n a b : ℕ) (T : Finset Ω) :=
  ∀ x ∈ T, ∃ t ∈ Ico a b, ∃ p < n, x ∈ B t p

lemma within (h : Rays n a b μ X B) (ht : turns B n a b T) (hd : 0 < d) (hs : b-a ≤ d)
    (mid : ∀ t ∈ Ico a b, d ≤ t ∧ d ≤ n-1-t) :
    mass μ T ≤ 8*d + ∑ t ∈ Ico a b, (8*A n d + 4*n*side n d t) := by
  classical
  let near := fun x => X x < 4*d ∨ n-1-X x < 4*d
  let U := T.filter near
  let V := T.filter (fun x => ¬ near x)
  have hm : mass μ T = mass μ U + mass μ V := (sum_filter_add_sum_filter_not T near μ).symm
  have hu : mass μ U ≤ 8*d := by
    let rail := fun i => if i < 4*d then i else n-1-(i-4*d)
    refine le_trans (cover (I:=range (8*d)) h.pos (fun i => univ.filter
      (fun x => X x = rail i)) (fun _ => 1) ?_ (fun i _ => h.marginal _)) (by simp)
    intro x hx
    have hv := (mem_filter.mp hx).2
    unfold near at hv
    have hr := h.rangeX x
    by_cases hh : X x < 4*d
    · exact ⟨X x,mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _,by simp [rail,hh]⟩⟩
    exact ⟨4*d+(n-1-X x),mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ _,
      by unfold rail;split <;> omega⟩⟩
  rw [hm]
  apply add_le_add hu
  let gates t p := if d ≤ p ∧ d ≤ n-1-p then B t p else ∅
  apply cover h.pos (fun t => (range n).biUnion (gates t))
  · intro x hx
    obtain ⟨hx',hf⟩ := mem_filter.mp hx
    obtain ⟨t,ht',p,hp,hb⟩ := ht x hx'
    obtain ⟨h1,h2⟩ := h.speed t ht' p hp x hb
    unfold near at hf
    exact ⟨t,ht',mem_biUnion.mpr ⟨p,mem_range.mpr hp,by unfold gates;split;exact hb;omega⟩⟩
  intro t ht'
  refine le_trans ?_ (column_bound hd (mid t ht').1 (mid t ht').2)
  unfold bars
  apply cover h.pos (gates t) (fun p => if d ≤ p ∧ d ≤ n-1-p then
    2/(1+(clementsK n p t:ℝ)) else 0) (fun x hx => mem_biUnion.mp hx)
  intro p hp
  unfold gates
  split
  · exact h.stay t ht' p (mem_range.mp hp)
  · simp [mass]

def amount (n d a b : ℕ) := ∑ t ∈ Ico a b, bill n d t

theorem bad_charge (h : Rays n a b μ X B) (ht : turns B n a b T) (hd : 0 < d)
    (hs : b-a ≤ d) :
    (↑(b-a:ℕ):ℝ)^2 * mass μ T ≤ (d:ℝ)^2 * amount n d a b := by
  let l : ℝ := ↑(b-a:ℕ)
  have hl : l ≤ d := by unfold l; exact_mod_cast hs
  have hl' : 0 ≤ l := by unfold l; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  change l^2 * _ ≤ _
  by_cases mid : ∀ t ∈ Ico a b, d ≤ t ∧ d ≤ n-1-t
  · let W := ∑ t ∈ Ico a b, (8*A n d + 4*n*side n d t)
    have hw : 0 ≤ W := sum_nonneg fun t _ => by
      have := A_pos (n:=n) hd
      have := side_pos n d t
      positivity
    have ha : amount n d a b = 8*l + W := by
      simp only [amount,bill,add_assoc, sum_add_distrib,W,l,sum_const,Nat.card_Ico,nsmul_eq_mul]
      ring
    rw [ha]
    refine (mul_le_mul_of_nonneg_left (within h ht hd hs mid) (sq_nonneg l)).trans ?_
    change l^2*(8*d+W) ≤ _
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl' hl 2) hw,
      mul_le_mul_of_nonneg_left hl (mul_nonneg hl' hd'.le)]
  push Not at mid
  obtain ⟨t,ht',he⟩ := mid
  have hc (j : ℕ) (hj : j ∈ Ico a b) : (n:ℝ) ≤ d*bill n d j := by
    have hp (s : ℕ) (hh : s < 2*d) : 1 ≤ (d:ℝ)*4*inv d s := by
      have h' : (d:ℝ)+s+1 ≤ d*4 := by exact_mod_cast (by omega : d+s+1 ≤ d*4)
      unfold inv
      field_simp
      linarith
    rw [mem_Ico] at hj ht'
    have hn (s : ℕ) : 0 ≤ inv d s := by unfold inv; positivity
    have hlb : 1 ≤ (d:ℝ)*4*side n d j := by
      unfold side
      have hv : j < 2*d ∨ n-1-j < 2*d := by omega
      rcases hv with hv|hv
      · nlinarith [hp j hv,hn (n-1-j)]
      · nlinarith [hp _ hv,hn j]
    unfold bill
    linarith [mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg hd'.le (A_pos (n:=n) hd),hd']
  have hm : mass μ T ≤ n := le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun x _ _ => h.pos x)) h.total.le
  have hsum := sum_le_sum hc
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,← Finset.mul_sum] at hsum
  change l*n ≤ (d:ℝ)*amount n d a b at hsum
  linarith [mul_le_mul_of_nonneg_left hsum hd'.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hl' (Nat.cast_nonneg (α:=ℝ) n)),
    mul_le_mul_of_nonneg_left hm (sq_nonneg l)]

end
end PhotonicMesh.Predict
