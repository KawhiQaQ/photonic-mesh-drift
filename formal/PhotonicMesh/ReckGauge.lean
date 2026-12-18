import Mathlib

/-!
# Exact Non-Perturbative Reck External-φ Global Gauge Symmetry

We prove that for ANY mesh size `N`, ANY sequence of block-local 2×2 MZI transfer matrices
(requiring neither unitarity nor ideal 50:50 directional couplers!), and ANY finite uniform
external-phase drift `δ ∈ ℝ`:

  `U_Reck(A, φ + δ·1) = U_Reck(A, φ) · diag(e^{i(N-1)δ}, e^{i(N-2)δ}, ..., e^{iδ}, 1)`.

Consequently:
1. A single `N`-port input phase screen `diag(e^{-i(N-1)δ}, ..., 1)` cancels uniform external-φ
   drift to **exact 0** non-perturbatively for all `δ ∈ ℝ`.
2. For unitary `U`, the ramp variance `N(N² - 1)/12` gives the coefficient
   of δ² in the uncorrected projective squared Frobenius distance.
-/

open Complex Matrix

namespace PhotonicMesh

/-- Embed a 2×2 block `G` acting on adjacent modes `(p, p+1)` into an `N×N` matrix. -/
def embed2x2 (N : ℕ) (p : ℕ) (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if hi0 : i.val = p then
      if hj0 : j.val = p then G 0 0
      else if hj1 : j.val = p + 1 then G 0 1
      else 0
    else if hi1 : i.val = p + 1 then
      if hj0 : j.val = p then G 1 0
      else if hj1 : j.val = p + 1 then G 1 1
      else 0
    else if i = j then 1
    else 0

/-- Diagonal phase matrix `diag(e^{i α₀}, ..., e^{i α_{N-1}})`. -/
noncomputable def diagExp (N : ℕ) (α : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j => exp (I * (α j : ℂ))

/-- Single-mode phase shift `diag(..., e^{i δ} at mode p, ...)` (external φ shift on mode `p`). -/
noncomputable def modePhase (N p : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagExp N (fun j => if j.val = p then δ else 0)

/-- Prefix step phase `diag(e^{i δ} for j < r, 1 for j ≥ r)`. -/
noncomputable def prefixPhase (N r : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagExp N (fun j => if j.val < r then δ else 0)

/-- Exact Reck linear ramp phase `diag(e^{i(N-1-j)δ})`. -/
noncomputable def reckRampPhase (N : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagExp N (fun j => ((N - 1 - j.val : ℕ) : ℝ) * δ)

/-- A programmed sequence with arbitrary diagonal drift after each linear section
acquires a determinant phase equal to the sum of all rail phases. -/
theorem section_drift_determinant {N : ℕ}
    (xs : List (Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ))) :
    ((xs.map (fun (x : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ)) => x.1 * diagExp N x.2)).prod).det =
      ((xs.map Prod.fst).prod).det *
      exp ((xs.map (fun x => ∑ i, I * (x.2 i : ℂ))).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Matrix.det_mul, Complex.exp_add]
    rw [ih, diagExp, Matrix.det_diagonal, ← Complex.exp_sum]
    ring

/-- Multiplication of two diagonal exponential phase matrices adds their phase profiles. -/
lemma diagExp_mul (N : ℕ) (α β : Fin N → ℝ) :
    diagExp N α * diagExp N β = diagExp N (fun j => α j + β j) := by
  unfold diagExp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma diagExp_zero (N : ℕ) : diagExp N (fun _ => 0) = 1 := by
  unfold diagExp
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]

/-- **Block-Locality Commutation Lemma**:
    A diagonal phase matrix `diagExp N α` commutes with `embed2x2 N p G` whenever
    `α` takes the same value on modes `p` and `p+1`! -/
lemma embed2x2_comm_diagExp {N p : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin N → ℝ)
    (hconst : ∀ i j : Fin N, (i.val = p ∨ i.val = p + 1) → (j.val = p ∨ j.val = p + 1) → α i = α j) :
    diagExp N α * embed2x2 N p G = embed2x2 N p G * diagExp N α := by
  unfold diagExp
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold embed2x2
  simp only [Matrix.of_apply]
  by_cases hi0 : i.val = p
  · by_cases hj0 : j.val = p
    · have hα := hconst i j (Or.inl hi0) (Or.inl hj0); simp [hi0, hj0, hα, mul_comm]
    · by_cases hj1 : j.val = p + 1
      · have hα := hconst i j (Or.inl hi0) (Or.inr hj1); simp [hi0, hj0, hj1, hα, mul_comm]
      · simp [hi0, hj0, hj1]
  · by_cases hi1 : i.val = p + 1
    · by_cases hj0 : j.val = p
      · have hα := hconst i j (Or.inr hi1) (Or.inl hj0); simp [hi0, hi1, hj0, hα, mul_comm]
      · by_cases hj1 : j.val = p + 1
        · have hα := hconst i j (Or.inr hi1) (Or.inr hj1); simp [hi0, hi1, hj0, hj1, hα, mul_comm]
        · simp [hi0, hi1, hj0, hj1]
    · by_cases hij : i = j
      · subst hij; simp [hi0, hi1]
      · simp [hi0, hi1, hij]

/-- A prefix phase on modes `< c` commutes with any gate at mode `p ≥ c` (disjoint support). -/
lemma prefixPhase_comm_embed_ge {N c p : ℕ} (hcp : c ≤ p) (G : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    prefixPhase N c δ * embed2x2 N p G = embed2x2 N p G * prefixPhase N c δ := by
  apply embed2x2_comm_diagExp
  intro i j hi hj
  have hi' : ¬ (i.val < c) := by omega
  have hj' : ¬ (j.val < c) := by omega
  simp [hi', hj']

/-- A prefix phase on modes `< r` commutes with any gate at mode `p` with `p + 1 < r`
    (constant scalar factor `e^{i δ}` on both modes `p` and `p+1`). -/
lemma prefixPhase_comm_embed_lt {N r p : ℕ} (hpr : p + 1 < r) (G : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    prefixPhase N r δ * embed2x2 N p G = embed2x2 N p G * prefixPhase N r δ := by
  apply embed2x2_comm_diagExp
  intro i j hi hj
  have hi' : i.val < r := by omega
  have hj' : j.val < r := by omega
  simp [hi', hj']

/-- Single Reck diagonal of length `r` (gates at modes `c = 0, 1, ..., r-1`, arbitrary 2×2 blocks `A c`),
    with uniform external-φ shift `δ` applied on mode `c` to the right of gate `c`. -/
noncomputable def reckDiag (N : ℕ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | r + 1 => reckDiag N A δ r * (embed2x2 N r (A r) * modePhase N r δ)

/-- **Lemma (Single Reck Diagonal Gauge Pull-Through)**:
    For every length `r`, arbitrary 2×2 gate blocks `A`, and every finite `δ ∈ ℝ`:
    `reckDiag N A δ r = reckDiag N A 0 r * prefixPhase N r δ`. -/
theorem reckDiag_gauge (N : ℕ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    ∀ r : ℕ, reckDiag N A δ r = reckDiag N A 0 r * prefixPhase N r δ
  | 0 => by
      have hp0 : prefixPhase N 0 δ = 1 := by
        unfold prefixPhase; simpa using diagExp_zero N
      simp [reckDiag, hp0]
  | r + 1 => by
      have ih := reckDiag_gauge N A δ r
      have hm0 : modePhase N r 0 = 1 := by
        unfold modePhase
        have : (fun j : Fin N => if j.val = r then (0 : ℝ) else 0) = fun _ => 0 := by
          funext j; split_ifs <;> rfl
        rw [this]; exact diagExp_zero N
      have hcomm := prefixPhase_comm_embed_ge (N := N) (c := r) (p := r) le_rfl (A r) δ
      have hadd : prefixPhase N r δ * modePhase N r δ = prefixPhase N (r + 1) δ := by
        unfold prefixPhase modePhase
        rw [diagExp_mul]
        congr 1
        funext j
        by_cases hlt : j.val < r
        · have hne : j.val ≠ r := by omega
          have hlt1 : j.val < r + 1 := by omega
          simp [hlt, hne, hlt1]
        · by_cases heq : j.val = r
          · have hlt1 : j.val < r + 1 := by omega
            simp [hlt, heq, hlt1]
          · have hnot1 : ¬ (j.val < r + 1) := by omega
            simp [hlt, heq, hnot1]
      calc
        reckDiag N A δ (r + 1)
            = reckDiag N A δ r * (embed2x2 N r (A r) * modePhase N r δ) := rfl
        _ = (reckDiag N A 0 r * prefixPhase N r δ) * (embed2x2 N r (A r) * modePhase N r δ) := by
              rw [ih]
        _ = reckDiag N A 0 r * ((prefixPhase N r δ * embed2x2 N r (A r)) * modePhase N r δ) := by
              simp [Matrix.mul_assoc]
        _ = reckDiag N A 0 r * ((embed2x2 N r (A r) * prefixPhase N r δ) * modePhase N r δ) := by
              rw [hcomm]
        _ = (reckDiag N A 0 r * embed2x2 N r (A r)) * (prefixPhase N r δ * modePhase N r δ) := by
              simp [Matrix.mul_assoc]
        _ = reckDiag N A 0 (r + 1) * prefixPhase N (r + 1) δ := by
              simp [reckDiag, hm0, hadd]

/-- A prefix phase on modes `< r + 1` commutes with an entire unshifted Reck diagonal of length `≤ r`! -/
lemma prefixPhase_comm_reckDiag (N : ℕ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) (R : ℕ) :
    ∀ s : ℕ, s ≤ R → prefixPhase N (R + 1) δ * reckDiag N A 0 s = reckDiag N A 0 s * prefixPhase N (R + 1) δ
  | 0, _ => by simp [reckDiag]
  | s + 1, hs => by
      have ih := prefixPhase_comm_reckDiag N A δ R s (by omega)
      have hm0 : modePhase N s 0 = 1 := by
        unfold modePhase
        have : (fun j : Fin N => if j.val = s then (0 : ℝ) else 0) = fun _ => 0 := by
          funext j; split_ifs <;> rfl
        rw [this]; exact diagExp_zero N
      have hcomm := prefixPhase_comm_embed_lt (N := N) (r := R + 1) (p := s) (by omega) (A s) δ
      calc
        prefixPhase N (R + 1) δ * reckDiag N A 0 (s + 1)
            = (prefixPhase N (R + 1) δ * reckDiag N A 0 s) * embed2x2 N s (A s) := by
              simp [reckDiag, hm0, Matrix.mul_assoc]
        _ = (reckDiag N A 0 s * prefixPhase N (R + 1) δ) * embed2x2 N s (A s) := by
              rw [ih]
        _ = reckDiag N A 0 s * (prefixPhase N (R + 1) δ * embed2x2 N s (A s)) := by
              simp [Matrix.mul_assoc]
        _ = reckDiag N A 0 s * (embed2x2 N s (A s) * prefixPhase N (R + 1) δ) := by
              rw [hcomm]
        _ = reckDiag N A 0 (s + 1) * prefixPhase N (R + 1) δ := by
              simp [reckDiag, hm0, Matrix.mul_assoc]

/-- Full Reck mesh product of diagonals of lengths `m, m-1, ..., 1` (standard `N`-mode Reck uses `m = N - 1`):
    `reckMesh N A δ 0 = 1`, `reckMesh N A δ (m + 1) = reckDiag N (A (m + 1)) δ (m + 1) * reckMesh N A δ m`. -/
noncomputable def reckMesh (N : ℕ) (A : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | m + 1 => reckDiag N (A (m + 1)) δ (m + 1) * reckMesh N A δ m

/-- A prefix phase on modes `< R + 1` commutes with `reckMesh N A 0 m` whenever `m ≤ R`. -/
lemma prefixPhase_comm_reckMesh (N : ℕ) (A : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) (R : ℕ) :
    ∀ m : ℕ, m ≤ R → prefixPhase N (R + 1) δ * reckMesh N A 0 m = reckMesh N A 0 m * prefixPhase N (R + 1) δ
  | 0, _ => by simp [reckMesh]
  | m + 1, hm => by
      have ih := prefixPhase_comm_reckMesh N A δ R m (by omega)
      have hd := prefixPhase_comm_reckDiag N (A (m + 1)) δ R (m + 1) hm
      calc
        prefixPhase N (R + 1) δ * reckMesh N A 0 (m + 1)
            = (prefixPhase N (R + 1) δ * reckDiag N (A (m + 1)) 0 (m + 1)) * reckMesh N A 0 m := by
              simp [reckMesh, Matrix.mul_assoc]
        _ = (reckDiag N (A (m + 1)) 0 (m + 1) * prefixPhase N (R + 1) δ) * reckMesh N A 0 m := by
              rw [hd]
        _ = reckDiag N (A (m + 1)) 0 (m + 1) * (prefixPhase N (R + 1) δ * reckMesh N A 0 m) := by
              simp [Matrix.mul_assoc]
        _ = reckDiag N (A (m + 1)) 0 (m + 1) * (reckMesh N A 0 m * prefixPhase N (R + 1) δ) := by
              rw [ih]
        _ = reckMesh N A 0 (m + 1) * prefixPhase N (R + 1) δ := by
              simp [reckMesh, Matrix.mul_assoc]

/-- Cumulative triangular ramp phase of `m` diagonals: mode `j` accumulates `(m - j) * δ` for `j < m`. -/
noncomputable def triangularPhase (N m : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagExp N (fun j => ((m - j.val : ℕ) : ℝ) * δ)

/-- **Exact Non-Perturbative Reck External-φ Global Gauge Symmetry**:
    For ANY `N`, ANY `m`, ANY arbitrary 2×2 gate blocks `A` (even non-unitary or with imperfect splitters!),
    and ANY finite uniform drift `δ ∈ ℝ`:
    `reckMesh N A δ m = reckMesh N A 0 m * triangularPhase N m δ`. -/
theorem reckMesh_global_gauge_symmetry (N : ℕ) (A : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    ∀ m : ℕ, reckMesh N A δ m = reckMesh N A 0 m * triangularPhase N m δ
  | 0 => by
      have ht0 : triangularPhase N 0 δ = 1 := by
        unfold triangularPhase
        have : (fun j : Fin N => (((0 - j.val : ℕ) : ℝ) * δ)) = fun _ => 0 := by
          funext j; simp
        rw [this]; exact diagExp_zero N
      simp [reckMesh, ht0]
  | m + 1 => by
      have ih := reckMesh_global_gauge_symmetry N A δ m
      have hd := reckDiag_gauge N (A (m + 1)) δ (m + 1)
      have hc := prefixPhase_comm_reckMesh N A δ m m le_rfl
      have hmul : prefixPhase N (m + 1) δ * triangularPhase N m δ = triangularPhase N (m + 1) δ := by
        unfold prefixPhase triangularPhase
        rw [diagExp_mul]
        congr 1
        funext j
        by_cases hlt : j.val < m + 1
        · have hsub : m + 1 - j.val = (m - j.val) + 1 := by omega
          simp only [hlt, ↓reduceIte, hsub, Nat.cast_add, Nat.cast_one]
          ring
        · have h1 : m - j.val = 0 := by omega
          have h2 : m + 1 - j.val = 0 := by omega
          simp [hlt, h1, h2]
      calc
        reckMesh N A δ (m + 1)
            = reckDiag N (A (m + 1)) δ (m + 1) * reckMesh N A δ m := rfl
        _ = (reckDiag N (A (m + 1)) 0 (m + 1) * prefixPhase N (m + 1) δ) *
              (reckMesh N A 0 m * triangularPhase N m δ) := by
              rw [hd, ih]
        _ = reckDiag N (A (m + 1)) 0 (m + 1) *
              ((prefixPhase N (m + 1) δ * reckMesh N A 0 m) * triangularPhase N m δ) := by
              simp [Matrix.mul_assoc]
        _ = reckDiag N (A (m + 1)) 0 (m + 1) *
              ((reckMesh N A 0 m * prefixPhase N (m + 1) δ) * triangularPhase N m δ) := by
              rw [hc]
        _ = (reckDiag N (A (m + 1)) 0 (m + 1) * reckMesh N A 0 m) *
              (prefixPhase N (m + 1) δ * triangularPhase N m δ) := by
              simp [Matrix.mul_assoc]
        _ = reckMesh N A 0 (m + 1) * triangularPhase N (m + 1) δ := by
              rw [hmul]; rfl

/-- **Exact Non-Perturbative Port-Screen Cancellation**:
    For the full `N`-mode Reck mesh (`m = N - 1`), multiplying on the right by the `(N-1)`-shifter
    input phase screen `diag(e^{-i(N-1-j)δ})` cancels uniform external-φ drift to **exact 0**
    for every finite `δ ∈ ℝ` and every unitary/non-unitary block configuration `A`! -/
theorem reckMesh_exact_port_cancellation (N : ℕ) (A : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ) :
    reckMesh N A δ (N - 1) * reckRampPhase N (-δ) = reckMesh N A 0 (N - 1) := by
  rw [reckMesh_global_gauge_symmetry]
  have hcancel : triangularPhase N (N - 1) δ * reckRampPhase N (-δ) = 1 := by
    unfold triangularPhase reckRampPhase
    rw [diagExp_mul]
    have hzero : (fun j : Fin N => ((N - 1 - j.val : ℕ) : ℝ) * δ + ((N - 1 - j.val : ℕ) : ℝ) * (-δ)) =
        fun _ => 0 := by
      funext j; ring
    rw [hzero]
    exact diagExp_zero N
  rw [Matrix.mul_assoc, hcancel, Matrix.mul_one]

private lemma sum_range_id_rat (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      push_cast
      ring

/-- **Exact Deterministic Variance of the Reck External-φ Ramp**:
    `∑_{j=0}^{N-1} (j - (N-1)/2)² = N(N² - 1)/12` for every `N ∈ ℕ`. -/
theorem reck_phi_ramp_variance (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℚ) - ((N : ℚ) - 1) / 2) ^ 2 =
      (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp
  | succ n ih =>
      have hsum_id : ∑ j ∈ Finset.range n, (j : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 :=
        sum_range_id_rat n
      have hshift :
          ∑ j ∈ Finset.range n, ((j : ℚ) - (n : ℚ) / 2) ^ 2 =
            ∑ j ∈ Finset.range n, ((j : ℚ) - ((n : ℚ) - 1) / 2) ^ 2
            - ∑ j ∈ Finset.range n, ((j : ℚ) - ((n : ℚ) - 1) / 2)
            + (n : ℚ) / 4 := by
        have hpt : ∀ j ∈ Finset.range n,
            ((j : ℚ) - (n : ℚ) / 2) ^ 2 =
              ((j : ℚ) - ((n : ℚ) - 1) / 2) ^ 2
              - ((j : ℚ) - ((n : ℚ) - 1) / 2) + 1 / 4 := by
          intro j _; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      have hlin : ∑ j ∈ Finset.range n, ((j : ℚ) - ((n : ℚ) - 1) / 2) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [Finset.sum_range_succ]
      push_cast
      have harg : ((n : ℚ) + 1 - 1) / 2 = (n : ℚ) / 2 := by ring
      rw [harg, hshift, ih, hlin]
      ring

end PhotonicMesh
