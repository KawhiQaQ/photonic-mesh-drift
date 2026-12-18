import PhotonicMesh.RussellMoment
import PhotonicMesh.HaarTransport

/-! Embed one physical MZI on any chosen pair, then compose independent
channel averages. Heterogeneous Russell parameters are allowed. -/
open Matrix
noncomputable section
namespace PhotonicMesh.Sample
variable {n : ℕ}

abbrev R (n : ℕ) := Fin 2 ⊕ Fin n
abbrev M (n : ℕ) := Matrix (R n) (R n) ℂ
structure Gate (n : ℕ) where
  order : Equiv.Perm (R n)
  k : ℝ
  pos : 0 < k

def embed (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : M n :=
  fromBlocks A 0 0 1

def circuit (g : Gate n) (u t : ℝ) : M n :=
  (embed n (mziT (angle g.k u) t)).submatrix g.order g.order

def mix (g : Gate n) (d : R n → ℂ) (i : R n) : ℂ :=
  let a := d (g.order.symm (.inl 0))
  let b := d (g.order.symm (.inl 1))
  match g.order i with
  | .inl j => ![(a+g.k*b)/(g.k+1),(b+g.k*a)/(g.k+1)] j
  | .inr _ => d i

def pull (A : M n) (g : Gate n) : M n :=
  Matrix.of fun i j => average (fun u t =>
    ((circuit g u t)ᴴ * A * circuit g u t) i j)

lemma const_avg (z : ℂ) : average (fun _ _ => z) = z := by
  simp [average, constant, intervalIntegral.integral_const]

lemma block_pair (A : Matrix (Fin 2) (Fin 2) ℂ) (d : R n → ℂ) (i j : Fin 2) :
    ((embed n A)ᴴ * diagonal d * embed n A) (.inl i) (.inl j) =
      (Aᴴ * !![d (.inl 0),0;0,d (.inl 1)] * A) i j := by
  have hd : !![d (.inl 0),0;0,d (.inl 1)] = diagonal (fun i => d (.inl i)) := by
    ext r l; fin_cases r <;> fin_cases l <;> simp
  rw [hd]
  simp [Matrix.mul_apply,Matrix.diagonal_apply,embed,Fintype.sum_sum_type,
    Matrix.conjTranspose_apply]

lemma perm_lift (e : Equiv.Perm (R n)) (A : M n) (d : R n → ℂ) (i j : R n) :
    ((A.submatrix e e)ᴴ * diagonal d * A.submatrix e e) i j =
    (Aᴴ * diagonal (d ∘ e.symm) * A) (e i) (e j) := by
  simp only [Matrix.mul_apply,Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, mul_ite, mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  apply Fintype.sum_equiv e
  intro r
  simp

theorem gate_pull (g : Gate n) (d : R n → ℂ) :
    pull (diagonal d) g = diagonal (mix g d) := by
  ext i j
  obtain ⟨a,rfl⟩ := g.order.symm.surjective i
  obtain ⟨b,rfl⟩ := g.order.symm.surjective j
  simp only [pull, Matrix.of_apply, circuit, perm_lift, Equiv.apply_symm_apply,
    Matrix.diagonal_apply]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [block_pair,mzi_mean g.pos]
      fin_cases i <;> fin_cases j <;> simp [mix]
    | inr j =>
      simp [embed,Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type,const_avg]
  | inr i =>
    cases b with
    | inl j =>
      simp [embed,Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type,const_avg]
    | inr j =>
      by_cases hij : i = j
      · subst j
        simp [embed,Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Fintype.sum_sum_type,const_avg,mix,Matrix.one_apply]
      · simp [embed,Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Fintype.sum_sum_type,const_avg,hij,Ne.symm hij,Matrix.one_apply]

def optical (A : M n) (gs : List (Gate n)) := gs.foldl pull A
def population (d : R n → ℂ) (gs : List (Gate n)) :=
  gs.foldl (fun v g => mix g v) d

theorem mesh_pull (gs : List (Gate n)) (d : R n → ℂ) :
    optical (diagonal d) gs = diagonal (population d gs) := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    change optical (pull (diagonal d) g) gs = diagonal (population (mix g d) gs)
    rw [gate_pull,ih]

theorem screen_overlap (gs : List (Gate n)) (a b : R n → ℂ) :
    (optical (diagonal a) gs * diagonal b).trace = ∑ i, population a gs i * b i := by
  rw [mesh_pull,diagonal_mul_diagonal,trace_diagonal]

end PhotonicMesh.Sample
