import Mathlib

/-!
# MZI Generator Decomposition, Exact φ-Dephasing, and Markov Reduction

This module formalizes the exact 2×2 operator algebra underlying the trace-channel
selection rule in Mach–Zehnder interferometer (MZI) meshes:
1. Exact 50:50 beamsplitter `B` and MZI transfer matrix `T(θ, φ)`.
2. Decomposition of the internal single-arm phase-shifter generator into
   common-mode trace (`(1/2) I₂`) plus traceless Pauli-Y (`(1/2) σ_y`).
3. Exact conjugation `T(θ, φ)† σ_y T(θ, φ)` is independent of `θ` and purely off-diagonal,
   hence annihilated by φ-dephasing. A traceless diagonal generator can survive.
4. Exact preservation of diagonal operators under φ-dephasing, yielding the doubly
   stochastic bar/cross Markov transition matrix `M(k)`.
-/

open Complex Matrix

namespace PhotonicMesh

/-- 50:50 symmetric directional coupler `B = (1/√2) [[1, i], [i, 1]]`. -/
noncomputable def B_mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / Real.sqrt 2 : ℂ), I / Real.sqrt 2;
     I / Real.sqrt 2, (1 / Real.sqrt 2 : ℂ)]

/-- Diagonal phase matrix `diag(e^{i α}, 1)`. -/
noncomputable def phaseDiag (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (I * α), 0; 0, 1]

/-- Standard single-arm MZI block `T(θ, φ) = B · diag(e^{i θ}, 1) · B · diag(e^{i φ}, 1)`. -/
noncomputable def mziT (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  B_mat * phaseDiag θ * B_mat * phaseDiag φ

/-- Upper-arm projector `|0⟩⟨0|`. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Lower-arm projector `|1⟩⟨1|`. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Pauli-Y matrix `σ_y = [[0, -i], [i, 0]]`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Exact 2-point φ-dephasing channel (equals the Haar Unif[0, 2π) average by φ ↦ φ + π shift). -/
noncomputable def phiDephase (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((phaseDiag 0)ᴴ * A * phaseDiag 0 + (phaseDiag Real.pi)ᴴ * A * phaseDiag Real.pi)

/-- 2×2 Russell Haar Markov transition matrix `M(k)` with bar = `1/(k+1)`, cross = `k/(k+1)`. -/
def markovBlock (k : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 / (k + 1), k / (k + 1);
     k / (k + 1), 1 / (k + 1)]

private lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [sq]
  norm_cast
  exact Real.mul_self_sqrt (by norm_num)

private lemma sqrt2_ne_zero_complex : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have h2 := sqrt2_sq_complex
  rw [h] at h2
  norm_num at h2

private lemma conj_exp_I_mul (α : ℝ) : (starRingEnd ℂ) (exp (I * α)) = exp (-(I * α)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma exp_I_mul_conj (α : ℝ) : exp (-(I * α)) * exp (I * α) = 1 := by
  rw [← Complex.exp_add]
  simp

private lemma exp_I_mul_conj' (α : ℝ) : exp (I * α) * exp (-(I * α)) = 1 := by
  rw [← Complex.exp_add]
  simp

/-- `B_mat` is unitary (`B† B = 1`). -/
theorem B_mat_unitary : B_matᴴ * B_mat = 1 := by
  have hsq := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    field_simp [hne] <;>
    simp [hsq, Complex.I_sq] <;> ring

/-- `phaseDiag α` is unitary (`D(α)† D(α) = 1`). -/
theorem phaseDiag_unitary (α : ℝ) : (phaseDiag α)ᴴ * phaseDiag α = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul, exp_I_mul_conj]

/-- Every MZI transfer matrix `T(θ, φ)` is unitary. -/
theorem mziT_unitary (θ φ : ℝ) : (mziT θ φ)ᴴ * mziT θ φ = 1 := by
  unfold mziT
  calc
    (B_mat * phaseDiag θ * B_mat * phaseDiag φ)ᴴ * (B_mat * phaseDiag θ * B_mat * phaseDiag φ)
        = (phaseDiag φ)ᴴ * (B_matᴴ * ((phaseDiag θ)ᴴ * ((B_matᴴ * B_mat) * phaseDiag θ) * B_mat)) * phaseDiag φ := by
          simp [Matrix.mul_assoc]
    _ = (phaseDiag φ)ᴴ * (B_matᴴ * (((phaseDiag θ)ᴴ * phaseDiag θ) * B_mat)) * phaseDiag φ := by
          rw [B_mat_unitary, one_mul]
    _ = (phaseDiag φ)ᴴ * ((B_matᴴ * B_mat) * phaseDiag φ) := by
          rw [phaseDiag_unitary, one_mul, Matrix.mul_assoc]
    _ = 1 := by
          rw [B_mat_unitary, one_mul, phaseDiag_unitary]

/-- Exact internal-shifter generator decomposition:
    `B |0⟩⟨0| B† = (1/2) I₂ + (1/2) σ_y`. -/
theorem theta_generator_decomp :
    B_mat * proj0 * B_matᴴ = ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℂ)) • sigmaY := by
  have hsq := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B_mat, proj0, sigmaY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    field_simp [hne] <;>
    simp [hsq, Complex.I_sq] <;> ring

/-- Exact conjugation of `σ_y` by `T(θ, φ)`:
    `T(θ, φ)† σ_y T(θ, φ) = [[0, i e^{-i φ}], [-i e^{i φ}, 0]]` — completely independent of `θ`! -/
theorem sigmaY_exact_conjugation (θ φ : ℝ) :
    (mziT θ φ)ᴴ * sigmaY * mziT θ φ = !![0, I * exp (-(I * φ)); -I * exp (I * φ), 0] := by
  have hsq := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  have hBσB : B_matᴴ * sigmaY * B_mat = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_mat, sigmaY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      field_simp [hne] <;>
      simp [hsq, Complex.I_sq] <;> ring
  have hDσD : (phaseDiag θ)ᴴ * !![(1 : ℂ), 0; 0, -1] * phaseDiag θ = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        conj_exp_I_mul, exp_I_mul_conj]
  have hBσzB : B_matᴴ * !![(1 : ℂ), 0; 0, -1] * B_mat = !![0, I; -I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      field_simp [hne] <;>
      simp [hsq, Complex.I_sq] <;> ring
  have hcore :
      (mziT θ φ)ᴴ * sigmaY * mziT θ φ =
        (phaseDiag φ)ᴴ * (B_matᴴ * ((phaseDiag θ)ᴴ * (B_matᴴ * sigmaY * B_mat) * phaseDiag θ) * B_mat) * phaseDiag φ := by
    unfold mziT
    simp [Matrix.mul_assoc]
  rw [hcore, hBσB, hDσD, hBσzB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul] <;> ring

/-- Exact φ-dephasing annihilates all off-diagonal entries and preserves diagonal entries. -/
theorem phiDephase_eq_diag (A : Matrix (Fin 2) (Fin 2) ℂ) :
    phiDephase A = !![A 0 0, 0; 0, A 1 1] := by
  have hpi : exp (I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hmpi : exp (-(I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, hpi]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiDephase, phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul, hpi, hmpi] <;> ring

/-- **Off-diagonal part of this internal shifter**:
    Under φ-dephasing, `T(θ, φ)† σ_y T(θ, φ)` vanishes identically for every `θ` and `φ`! -/
theorem sigmaY_vanishes_under_dephasing (θ φ : ℝ) :
    phiDephase ((mziT θ φ)ᴴ * sigmaY * mziT θ φ) = 0 := by
  rw [sigmaY_exact_conjugation, phiDephase_eq_diag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The local dephasing kernel consists exactly of matrices with zero diagonal. -/
theorem phiDephase_zero_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    phiDephase A = 0 ↔ A 0 0 = 0 ∧ A 1 1 = 0 := by
  rw [phiDephase_eq_diag]
  constructor
  · intro h
    exact ⟨congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h,
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h⟩
  · rintro ⟨h0,h1⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1]

/-- A population difference has trace zero. Its surviving diagonal is an
eigenvector of the Russell block, with nonzero eigenvalue whenever k ≠ 1, −1. -/
theorem markov_population_difference (k : ℚ) :
    (markovBlock k) *ᵥ ![1, -1] = ((1-k)/(k+1)) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [markovBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **Trace-Channel Selection Rule (Diagonal / Common-Mode Part)**:
    Conjugating any diagonal matrix `diag(d₀, d₁)` by `T(θ, φ)` and applying φ-dephasing
    yields the exact bar/cross Markov transition with `bar = sin²(θ/2)` and `cross = cos²(θ/2)`. -/
theorem diagonal_markov_channel (θ φ : ℝ) (d0 d1 : ℂ) :
    phiDephase ((mziT θ φ)ᴴ * !![d0, 0; 0, d1] * mziT θ φ) =
      !![((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * d0 + ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * d1, 0;
         0, ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * d0 + ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * d1] := by
  have hsq := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  have hcos_sin_exp : exp (I * θ) + exp (-(I * θ)) = 2 * Complex.cos θ := by
    rw [Complex.cos]
    have h1 : I * (θ : ℂ) = (θ : ℂ) * I := by ring
    have h2 : -(I * (θ : ℂ)) = -(θ : ℂ) * I := by ring
    rw [h2, h1]
    ring
  have hsin2 : ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = (1 - Complex.cos θ) / 2 := by
    have h2th : Real.cos (2 * (θ / 2)) = Real.cos θ := by congr 1; ring
    have hreal : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      rw [h2th] at hc
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    rw [hreal]; push_cast; rfl
  have hcos2 : ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) = (1 + Complex.cos θ) / 2 := by
    have h2th : Real.cos (2 * (θ / 2)) = Real.cos θ := by congr 1; ring
    have hreal : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      rw [h2th] at hc
      linarith
    rw [hreal]; push_cast; rfl
  have hBDB : B_mat * phaseDiag θ * B_mat =
      !![(exp (I * θ) - 1) / 2, I * (exp (I * θ) + 1) / 2;
         I * (exp (I * θ) + 1) / 2, (1 - exp (I * θ)) / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_mat, phaseDiag, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hne] <;> simp [hsq, Complex.I_sq] <;> ring
  rw [phiDephase_eq_diag]
  have hmzi : mziT θ φ = (B_mat * phaseDiag θ * B_mat) * phaseDiag φ := rfl
  rw [hmzi, hBDB]
  have heθ : exp (-(I * θ)) * exp (I * θ) = 1 := exp_I_mul_conj θ
  have heφ : exp (-(I * φ)) * exp (I * φ) = 1 := exp_I_mul_conj φ
  have heθφ : exp (-(I * θ)) * exp (I * θ) * (exp (-(I * φ)) * exp (I * φ)) = 1 := by
    rw [heθ, heφ, mul_one]
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j
  · simp [phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul, hsin2, hcos2, hconj2]
    linear_combination
      (d0 / 4) * (heθ - hcos_sin_exp) + (d1 / 4) * (heθ + hcos_sin_exp)
      + (d0 / 4 * (2 - exp (I * θ) - exp (-(I * θ)))
         + d1 / 4 * (2 + exp (I * θ) + exp (-(I * θ)))) * (heφ - 1)
      - (d1 / 4) * (exp (-(I * θ)) + 1) * (exp (I * θ) + 1) * exp (-(I * φ)) * exp (I * φ) * hI2
      + ((d0 + d1) / 4) * (heθφ - heθ - heφ)
  · simp
  · simp
  · simp [phaseDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul, hsin2, hcos2, hconj2]
    linear_combination
      (d0 / 4) * (heθ + hcos_sin_exp) + (d1 / 4) * (heθ - hcos_sin_exp)
      - (d0 / 4) * (exp (-(I * θ)) + 1) * (exp (I * θ) + 1) * hI2

/-- The Russell Markov block `M(k)` is symmetric and doubly stochastic for every `k ≠ -1`. -/
theorem markovBlock_doubly_stochastic {k : ℚ} (hk : k + 1 ≠ 0) :
    (markovBlock k)ᵀ = markovBlock k ∧
    (∀ i : Fin 2, ∑ j : Fin 2, markovBlock k i j = 1) ∧
    (∀ j : Fin 2, ∑ i : Fin 2, markovBlock k i j = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [markovBlock]
  · intro i; fin_cases i <;> (simp [markovBlock, Fin.sum_univ_two]; field_simp [hk]; try ring)
  · intro j; fin_cases j <;> (simp [markovBlock, Fin.sum_univ_two]; field_simp [hk]; try ring)

end PhotonicMesh
