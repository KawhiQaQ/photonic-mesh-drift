import PhotonicMesh.PhysicalGram

/-! Instantiate both sides of the spatial estimates on one and the same
program. Real and imaginary coordinates are kept, including all off-diagonals. -/
noncomputable section
namespace PhotonicMesh.Device
open Matrix Finset PhotonicMesh.Probe
variable {n : ℕ} (m : Mesh n)
abbrev Index (n : ℕ) := Grid n ⊕ Grid n
def z (g : Grid n) := mass m g / n
def coord : Index n → Grid n → ℝ
  | .inl (i,j),g => (Q m g i j).re - if i = j then z m g else 0
  | .inr (i,j),g => (Q m g i j).im

lemma expand (a b : Grid n) (i j : Fin n) :
    coord m (.inl (i,j)) a * coord m (.inl (i,j)) b +
    coord m (.inr (i,j)) a * coord m (.inr (i,j)) b =
      (Q m a i j * (Q m b)ᴴ j i).re -
      if i = j then W m i a * z m b + W m i b * z m a - z m a * z m b else 0 := by
  by_cases e : i = j
  · subst j
    simp [coord,W,Matrix.conjTranspose_apply,← starRingEnd_apply,Complex.mul_re]
    ring
  · simp [coord,e,Matrix.conjTranspose_apply,← starRingEnd_apply,Complex.mul_re]

theorem centered_gram (a b : Grid n) :
    G m a b - removed m a b = ∑ i, coord m i a * coord m i b := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  simp_rw [← sum_add_distrib,expand,sum_sub_distrib]
  have e : (Q m b)ᴴ = Q m b := self_mask _ _
  simp only [e,sum_ite_eq,mem_univ,↓reduceIte,← Complex.re_sum,
    ← Matrix.mul_apply, sum_sub_distrib,sum_add_distrib,← sum_mul,diag_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change G m a b - removed m a b = G m a b - _
  unfold removed z
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := a.1.isLt; omega)
  field_simp
  ring

def left (j : Fin (n/32)) : Fin n := ⟨j.val,by omega⟩
def right (j : Fin (n/32)) : Fin n := ⟨n-1-j.val,by omega⟩
def probeIndex (n : ℕ) : Fin (n/32) ⊕ Fin (n/32) → Index n
  | .inl j => .inl (left j,left j)
  | .inr j => .inl (right j,right j)

lemma distinct (n : ℕ) : Function.Injective (probeIndex n) := by
  intro a b e
  cases a <;> cases b <;>
    simp [probeIndex,left,right,Fin.ext_iff] at e ⊢ <;> omega

def missing (i : Index n) (g : Grid n) :=
  if ∃ j, probeIndex n j = i then 0 else coord m i g

lemma split_sum (a b : Grid n) :
    ∑ i, coord m i a * coord m i b =
      (∑ j, coord m (probeIndex n j) a * coord m (probeIndex n j) b) +
      ∑ i, missing m i a * missing m i b := by
  let f (i : Index n) := coord m i a * coord m i b
  have e (j) : f (probeIndex n j) = ∑ i, if probeIndex n j = i then f i else 0 := by simp
  change (∑ i, f i) = (∑ j, f (probeIndex n j)) + _
  simp_rw [e]
  rw [sum_comm (f:=fun j i => if probeIndex n j = i then f i else 0),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : ∃ j, probeIndex n j = i
  · obtain ⟨j,rfl⟩ := hi
    have eq (k) : probeIndex n k = probeIndex n j ↔ k = j := (distinct n).eq_iff
    simp [missing,eq]
  · have h (j) : probeIndex n j ≠ i := fun e => hi ⟨j,e⟩
    simp [h,missing,f]

def frame : Frame n (Index n) where
  w j := W m (left j)
  v j := W m (right j)
  z := z m
  rest := missing m
  hot j := physical_cone m (left j)
  cold j := physical_cone m (right j)
  G := G m
  T := removed m
  valid := physical_gram m
  coordinates a b := by
    rw [centered_gram,split_sum,Fintype.sum_sum_type,← sum_add_distrib]
    simp [probeIndex,coord,W]

theorem fixed_program (hn : 64 ≤ n) {a : ℝ} (ha : 0 < a) :
    (n:ℝ)^3 * (radius a (testShift a))^2 / 8388608 ≤
      response (G m) (removed m) (gauss a time height) ∧
    response (G m) (removed m) (gauss a time height) ≤ (n:ℝ)^3/2 :=
  gaussian_bounds hn (frame m) ha
end PhotonicMesh.Device
