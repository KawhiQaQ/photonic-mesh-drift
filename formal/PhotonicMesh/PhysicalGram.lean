import PhotonicMesh.MeshScaling

/-! Concrete Gram of conjugated diagonal masks on unitary, nearest-neighbour
columns. All signs and sum bounds are consequences of matrix identities. -/
noncomputable section
namespace PhotonicMesh.Device
open PhotonicMesh.Probe Matrix Finset
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def liftMask (A : Mat n) (w : Fin n → ℝ) :=
  A * diagonal (fun i => (w i : ℂ)) * Aᴴ

lemma diag_mask (A : Mat n) (w : Fin n → ℝ) (i : Fin n) :
    (liftMask A w i i).re = ∑ r, w r * Complex.normSq (A i r) := by
  simp only [liftMask,Matrix.mul_apply (M := A * _),mul_diagonal,conjTranspose_apply,
    Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_right_comm,← starRingEnd_apply,Complex.mul_conj]
  simp [mul_comm]

lemma self_mask (A : Mat n) (w : Fin n → ℝ) :
    (liftMask A w)ᴴ = liftMask A w := by
  have he : star (fun i => (w i : ℂ)) = (fun i => (w i : ℂ)) := by
    funext i; simp [← starRingEnd_apply,Pi.star_apply]
  simp [liftMask,diagonal_conjTranspose,Matrix.mul_assoc,he]

lemma stochastic (A : Mat n) (h : A * Aᴴ = 1) (i : Fin n) :
    (∑ r, Complex.normSq (A i r)) = 1 := by
  have e := diag_mask A (fun _ => 1) i
  simpa [liftMask,diagonal_one,h] using e.symm

theorem overlap (A B : Mat n) (w z : Fin n → ℝ) :
    (liftMask A w * liftMask B z).trace.re =
      ∑ r, w r * ∑ s, z s * Complex.normSq ((Aᴴ * B) r s) := by
  let D := diagonal (fun i => (w i : ℂ))
  have e : (liftMask A w * liftMask B z).trace =
      (D * liftMask (Aᴴ * B) z).trace := by
    change (A * D * Aᴴ * liftMask B z).trace = _
    rw [Matrix.mul_assoc A D,Matrix.mul_assoc A,Matrix.trace_mul_comm]
    simp [liftMask, Matrix.mul_assoc]
  rw [e,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  simp [D,Matrix.diagonal_mul,Complex.mul_re,diag_mask]

structure Mesh (n : ℕ) where
  U : ℕ → Mat n
  unit : ∀ t, (U t)ᴴ * U t = 1
  co : ∀ t, U t * (U t)ᴴ = 1
  near : ∀ t (k j : Fin n), k.val+1 < j.val ∨ j.val+1 < k.val → U t k j = 0
  mask : Grid n → Fin n → ℝ
  positive : ∀ g r, 0 ≤ mask g r
  pair : ∀ g r, mask g r ≠ 0 → r.val = g.2.val ∨ r.val = g.2.val+1
  gate : ∀ g, ∑ r, mask g r ≤ 1
  column : ∀ t r, ∑ p, mask (t,p) r ≤ 1/2
  full : ∀ t : Fin n, t.val%2 = 1 → ∀ r, ∑ p, mask (t,p) r = 1/2

variable (m : Mesh n)

lemma unitary_prefix (t : ℕ) :
    (meshPrefix m.U t)ᴴ * meshPrefix m.U t = 1 ∧
    meshPrefix m.U t * (meshPrefix m.U t)ᴴ = 1 := by
  induction t with
  | zero => simp [meshPrefix]
  | succ t ih =>
    rw [meshPrefix,conjTranspose_mul]
    constructor
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (meshPrefix m.U t)ᴴ,ih.1,mul_one,m.unit]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (m.U t),m.co,mul_one,ih.2]

def P (t : Fin n) := meshPrefix m.U t.val
def Q (g : Grid n) := liftMask (P m g.1) (m.mask g)
def G (g h : Grid n) := (Q m g * Q m h).trace.re
def mass (g : Grid n) := ∑ r, m.mask g r
def removed (g h : Grid n) := mass m g * mass m h / n
def W (j : Fin n) (g : Grid n) := (Q m g j j).re

lemma diag_sum (g : Grid n) : ∑ j, W m j g = mass m g := by
  have h : (Q m g).trace = (mass m g : ℂ) := by
    unfold Q P liftMask
    rw [Matrix.trace_mul_cycle,(unitary_prefix m _).1,one_mul,trace_diagonal]
    simp [mass]
  have e := congrArg Complex.re h
  simpa [Matrix.trace,Complex.re_sum,W] using e

lemma wallsum (A : Mat n) (h : A * Aᴴ = 1) (t r : Fin n) :
    (∑ p, ∑ s, m.mask (t,p) s * Complex.normSq (A r s)) ≤ 1/2 ∧
    (t.val%2 = 1 → (∑ p, ∑ s, m.mask (t,p) s * Complex.normSq (A r s)) = 1/2) := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  have e : (∑ s, 1/2 * Complex.normSq (A r s)) = 1/2 := by
    rw [← mul_sum,stochastic A h,mul_one]
  constructor
  · exact (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (m.column t s) (Complex.normSq_nonneg _)).trans e.le
  · intro ht
    simp_rw [m.full t ht]
    exact e

theorem physical_cone (j : Fin n) : Cone j.val (W m j) := by
  apply cone_of_local m.U m.near
  · intro i
    rw [W,Q,diag_mask]
    exact sum_nonneg (fun r _ => mul_nonneg (m.positive _ _) (Complex.normSq_nonneg _))
  · intro i hi
    rw [W,Q,diag_mask] at hi
    obtain ⟨r,_,he⟩ := exists_ne_zero_of_sum_ne_zero hi
    refine ⟨r,m.pair _ _ (left_ne_zero_of_mul he),?_⟩
    intro h
    exact he (by simp [P,h])
  · intro t ht
    simp only [W,Q,diag_mask]
    exact (wallsum m _ (unitary_prefix m _).2 t j).2 ht
  · intro t
    simp only [W,Q,diag_mask]
    exact (wallsum m _ (unitary_prefix m _).2 t j).1

theorem physical_gram : OpticalGram (G m) (removed m) := by
  have hn (g : Grid n) : 0 ≤ mass m g := sum_nonneg (fun _ _ => m.positive _ _)
  constructor
  · intro i j
    rw [G,Q,Q,overlap]
    exact sum_nonneg fun r _ => mul_nonneg (m.positive _ _)
      (sum_nonneg fun s _ => mul_nonneg (m.positive _ _) (Complex.normSq_nonneg _))
  · exact fun i j => div_nonneg (mul_nonneg (hn i) (hn j)) (by positivity)
  · intro i t
    let A := (P m i.1)ᴴ * P m t
    have ha : A * Aᴴ = 1 := by
      unfold A P
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
          Matrix.mul_assoc _ (meshPrefix m.U t.val), (unitary_prefix m _).2,
          mul_one,(unitary_prefix m _).1]
    simp only [G,Q,overlap]
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ r, m.mask i r * (1/2) := sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (wallsum m A ha t r).1 (m.positive i r)
      _ ≤ _ := by rw [← sum_mul]; linarith [m.gate i]
end PhotonicMesh.Device
