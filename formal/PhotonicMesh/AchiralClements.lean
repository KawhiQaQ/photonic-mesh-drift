import Mathlib
import PhotonicMesh.MZIAlgebra

/-!
# Alternating-arm Clements mesh

Moving the external phase to the opposite arm of a single MZI gives the stated
local gauge identity. For the Markov model, adding the two external generators
of one column pair leaves a global vector, one boundary defect and pair dipoles.
AlternatingBound.lean bounds the full accumulated Gram in the parity basis.
-/

open Complex Matrix

namespace PhotonicMesh

/-- Lower-arm diagonal phase matrix `diag(1, e^{i φ})`. -/
noncomputable def phaseDiagLower (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, exp (I * φ)]

/-- MZI block with external phase shifter `φ` placed on the **lower** arm (`p + 1`). -/
noncomputable def mziTLower (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  B_mat * phaseDiag θ * B_mat * phaseDiagLower φ

/-- **Exact 2×2 Gauge Equivalence of Lower-Arm External Phase Placement**:
    `mziTLower θ (-φ) = e^{-i φ} • mziT θ φ` for every `θ, φ ∈ ℝ`.
    The scalar in this identity multiplies the two active modes. -/
theorem mziTLower_gauge_equiv (θ φ : ℝ) :
    mziTLower θ (-φ) = exp (-(I * φ)) • mziT θ φ := by
  have hdiag : phaseDiagLower (-φ) = exp (-(I * φ)) • phaseDiag φ := by
    ext i j
    have he : exp (-(I * (φ : ℂ))) * exp (I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    fin_cases i <;> fin_cases j <;>
      simp [phaseDiagLower, phaseDiag, he]
  unfold mziTLower mziT
  rw [hdiag, Matrix.mul_smul]

/-- Apply a full even-mode column of disjoint 2×2 Markov gates on pairs `(2j, 2j+1)` (`j = 0..m-1`)
    with arbitrary positive weights `k : ℕ → ℚ` to a mode vector `v : ℕ → ℚ`. -/
def applyFullCol (m : ℕ) (k : ℕ → ℚ) (v : ℕ → ℚ) : ℕ → ℚ :=
  fun i =>
    if i < 2 * m then
      let j := i / 2
      let bar := 1 / (k j + 1)
      let cross := k j / (k j + 1)
      if i % 2 = 0 then bar * v (2 * j) + cross * v (2 * j + 1)
      else cross * v (2 * j) + bar * v (2 * j + 1)
    else v i

/-- Column `2a` (odd-pair column `(1,2), (3,4), ..., (2m-3, 2m-2)`) external-φ generator on upper arms:
    `1` on odd modes `1, 3, ..., 2m - 3`, `0` elsewhere. -/
def achiralEvenColGen (m : ℕ) : ℕ → ℚ :=
  fun i => if i < 2 * m - 1 ∧ i % 2 = 1 then 1 else 0

/-- Column `2a+1` (even-pair column `(0,1), (2,3), ..., (2m-2, 2m-1)`) external-φ generator on **lower** arms:
    `1` on odd modes `1, 3, ..., 2m - 1`, `0` elsewhere. -/
def achiralOddColGen (m : ℕ) : ℕ → ℚ :=
  fun i => if i < 2 * m ∧ i % 2 = 1 then 1 else 0

/-- **Exact Achiral Column-Pair Dipole Cancellation Identity**:
    For every `m ≥ 1`, every positive column weights `k : ℕ → ℚ` (`k j + 1 ≠ 0`),
    and every mode `i < 2 * m`:
    `(T_{2a+1} g_{2a} + g_{2a+1})_i - 1` equals:
    - `-1 / (k j + 1)` if `i = 2j` with `j < m - 1`,
    - `+1 / (k j + 1)` if `i = 2j + 1` with `j < m - 1`,
    - `-1` if `i = 2m - 2` (single boundary defect),
    - `0`  if `i = 2m - 1`!
    Thus the bulk chiral gradient cancels identically to `1_N`, leaving only a single
    boundary defect plus `O(1/(k+1))` bar-scattering dipoles! -/
theorem achiral_column_pair_identity (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℚ)
    (hk : ∀ j, k j + 1 ≠ 0) (i : ℕ) (hi : i < 2 * m) :
    applyFullCol m k (achiralEvenColGen m) i + achiralOddColGen m i - 1 =
      if i / 2 < m - 1 then
        if i % 2 = 0 then -(1 / (k (i / 2) + 1)) else 1 / (k (i / 2) + 1)
      else if i % 2 = 0 then -1 else 0 := by
  have hk_i : k (i / 2) + 1 ≠ 0 := hk (i / 2)
  unfold applyFullCol achiralEvenColGen achiralOddColGen
  simp only [hi, ↓reduceIte]
  set j := i / 2
  have h2j_mod : (2 * j) % 2 = 0 := by omega
  have h2j1_mod : (2 * j + 1) % 2 = 1 := by omega
  by_cases hj : j < m - 1
  · have h2j1_lt : 2 * j + 1 < 2 * m - 1 := by omega
    by_cases hmod : i % 2 = 0
    · simp only [hj, hmod, h2j_mod, h2j1_mod, h2j1_lt, ↓reduceIte, zero_ne_one, and_false, and_true]
      field_simp [hk_i]
      ring
    · have hmod1 : i % 2 = 1 := by omega
      simp only [hj, hmod1, h2j_mod, h2j1_mod, h2j1_lt, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true]
      field_simp [hk_i]
      ring
  · have hjeq : j = m - 1 := by omega
    have h2j1_notlt : ¬ (2 * j + 1 < 2 * m - 1) := by omega
    by_cases hmod : i % 2 = 0
    · simp only [hj, hmod, h2j_mod, h2j1_mod, h2j1_notlt, ↓reduceIte, zero_ne_one, and_false, false_and]
      ring
    · have hmod1 : i % 2 = 1 := by omega
      simp only [hj, hmod1, h2j_mod, h2j1_mod, h2j1_notlt, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and, and_true]
      ring

end PhotonicMesh
