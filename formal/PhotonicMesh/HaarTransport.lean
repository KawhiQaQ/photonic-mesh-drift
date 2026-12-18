import Mathlib

/-! The first Haar moment of an intervening optical layer. Signed row flips kill
off-diagonal entries and row swaps equalize diagonal entries. The external
integration variable represents all independently sampled endpoint layers. -/

open Matrix MeasureTheory
noncomputable section

namespace PhotonicMesh
namespace HaarTransport

abbrev Modes (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Layer (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

def rotate {n} (U : Layer n) (A : Modes n) : Modes n := U.val * A * U.valᴴ

private theorem rotate_mul {n} (V U : Layer n) (A : Modes n) :
    rotate (V * U) A = V.val * rotate U A * V.valᴴ := by
  simp [rotate, Matrix.mul_assoc]

private theorem trace_rotate {n} (U : Layer n) (A : Modes n) :
    (rotate U A).trace = A.trace := by
  unfold rotate
  rw [Matrix.trace_mul_cycle, ← star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self,
    Matrix.one_mul]

private theorem rotate_product {n} (U : Layer n) (A B : Modes n) :
    rotate U A * rotate U B = rotate U (A * B) := by
  have h : U.valᴴ * U.val = 1 := Matrix.UnitaryGroup.star_mul_self U
  unfold rotate
  calc _ = U.val * A * (U.valᴴ * U.val) * B * U.valᴴ := by simp [Matrix.mul_assoc]
       _ = _ := by rw [h, Matrix.mul_one]; simp [Matrix.mul_assoc]

/-- Cancel the common downstream suffix in a physical pair of tangent generators. -/
theorem physical_pair_overlap {n} (suffix last middle : Layer n) (A B : Modes n) :
    (rotate (suffix * (last * middle)) A * rotate suffix B).trace =
      ((last.valᴴ * B * last.val) * rotate middle A).trace := by
  have h : rotate (suffix * (last * middle)) A = rotate suffix (rotate (last * middle) A) :=
    rotate_mul ..
  rw [h, rotate_product, trace_rotate, rotate_mul]
  calc _ = ((last.val * rotate middle A) * (last.valᴴ * B)).trace := by simp [Matrix.mul_assoc]
       _ = _ := by rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]

private def rowSign {n} (i : Fin n) (j : Fin n) : ℂ := if i = j then -1 else 1

private def flip {n} (i : Fin n) : Layer n :=
  ⟨diagonal (rowSign i), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases hi : i = a <;> simp [rowSign, hi]
    · simp [hab]⟩

private def swapRows {n} (i j : Fin n) : Layer n :=
  ⟨Matrix.swap ℂ i j, by simp [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.swap_mul_self]⟩

variable {n : ℕ} [MeasurableSpace (Layer n)] [MeasurableMul (Layer n)]
variable (μ : Measure (Layer n)) [μ.IsMulLeftInvariant]

/-- Entrywise averaging over a normalized Haar layer sends a centered matrix to zero.
Only integrability of the diagonal entries is needed for the trace argument. -/
theorem centered_haar_entry (A : Modes n) (hA : A.trace = 0)
    (hint : ∀ i, Integrable (fun U : Layer n => rotate U A i i) μ) (i j : Fin n) :
    (∫ U : Layer n, rotate U A i j ∂μ) = 0 := by
  by_cases hij : i = j
  · subst j
    have hd (k : Fin n) : (∫ U : Layer n, rotate U A k k ∂μ) =
        ∫ U : Layer n, rotate U A i i ∂μ := by
      have h := integral_mul_left_eq_self (μ := μ) (fun U => rotate U A i i) (swapRows i k)
      simpa [rotate_mul, swapRows] using h
    have htr (U : Layer n) : ∑ k, rotate U A k k = 0 := by
      change (U.val * A * U.valᴴ).trace = 0
      rw [Matrix.trace_mul_cycle, ← star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self,
        Matrix.one_mul, hA]
    have hzero : (∑ k, ∫ U : Layer n, rotate U A k k ∂μ) = 0 := by
      rw [← integral_finsetSum Finset.univ (fun k _ => hint k)]
      simp_rw [htr]
      simp
    simp_rw [hd] at hzero
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    simpa [nsmul_eq_mul, hn] using hzero
  · have heq (U : Layer n) : rotate (flip i * U) A i j = -rotate U A i j := by
      rw [rotate_mul]
      simp [flip, diagonal_conjTranspose, mul_diagonal, diagonal_mul, rowSign, hij]
    have h := integral_mul_left_eq_self (μ := μ) (fun U => rotate U A i j) (flip i)
    simp only [heq, integral_neg] at h
    linear_combination -h / 2

/-- Averaged overlap with any fixed endpoint matrix across an independent Haar gap. -/
theorem centered_haar_overlap (A B : Modes n) (hA : A.trace = 0)
    (hint : ∀ i j, Integrable (fun U : Layer n => rotate U A i j) μ) :
    (∫ U : Layer n, (B * rotate U A).trace ∂μ) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, centered_haar_entry μ A hA (fun k => hint k k), mul_zero,
        Finset.sum_const_zero]
    · exact fun k _ => (hint k i).const_mul _
  · exact fun i _ => integrable_finsetSum _ (fun k _ => (hint k i).const_mul _)

/-- The product law separates the intervening Haar layer from both endpoints.
Endpoint matrices may depend on one another through the outer variable. -/
theorem independent_gap_overlap {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] [SFinite μ] (A B : Ω → Modes n) (hA : ∀ z, (A z).trace = 0)
    (hint : ∀ z i j, Integrable (fun U => rotate U (A z) i j) μ)
    (hp : Integrable (fun z : Ω × Layer n => (B z.1 * rotate z.2 (A z.1)).trace) (ν.prod μ)) :
    (∫ z : Ω × Layer n, (B z.1 * rotate z.2 (A z.1)).trace ∂(ν.prod μ)) = 0 := by
  rw [integral_prod _ hp]
  simp [centered_haar_overlap μ _ _ (hA _) (hint _)]

/-- Neighboring layers share an interface. Independence factors their trace overlap
into the product of the two endpoint means, without an intervening twirl. -/
theorem adjacent_overlap {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (ν : Measure Ω) (η : Measure Ψ) [SFinite ν] [SFinite η]
    (A : Ω → Modes n) (B : Ψ → Modes n)
    (ha : ∀ i j, Integrable (fun z => A z i j) ν)
    (hb : ∀ i j, Integrable (fun z => B z i j) η) :
    (∫ z : Ω × Ψ, (A z.1 * B z.2).trace ∂(ν.prod η)) =
      ∑ i, ∑ j, (∫ x, A x i j ∂ν) * (∫ y, B y j i ∂η) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact integral_prod_mul (μ := ν) (ν := η) (fun x => A x i j) (fun y => B y j i)
    · exact fun j _ => (ha i j).mul_prod (hb j i)
  · exact fun i _ => integrable_finsetSum _ (fun j _ => (ha i j).mul_prod (hb j i))

end HaarTransport
end PhotonicMesh
