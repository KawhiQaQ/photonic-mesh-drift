import Mathlib

/-!
# Theorems 2(b) & 4(b): Exact Finite-N Reck Common-Mode Formulas & Harmonic Port-Screen Theorem

For the Reck Markov recurrence this module derives the following formulas for
uniform common-mode drift and every `N ≥ 1` (`H_m^π = (1/2)(|p⟩⟨p| + |p+1⟩⟨p+1|)`):
1. Exact harmonic port profile (`reckState_exact`):
     `p_in^{Reck,π}(j) = p_out^{Reck,π}(j) = (3N - 1)/4 - H_N/2 - (j - H_j)/2` (`j < N`).
2. Exact uncalibrated cubic error (`reck_Epi_closed_form`):
     `E_Reck^π(N) = N³/24 - N²/4 - 19N/24 + (N + 1)/2 · H_N`.
3. Exact harmonic-square variance cancellation (`harmonic_sq_variance_cancel`):
     `∑_{j=0}^{N-1} H_j² - (1/N)(∑_{j=0}^{N-1} H_j)² = N - H_N`.
4. Exact port-screen variance (`reck_port_var_closed_form`):
     `Var(p_in) = N³/48 - N²/8 + 17N/48 - H_N/4`.
5. Exact port-compensated residual (`reck_Eport_closed_form`):
     `E_Reck,port^π(N) = E_Reck^π(N) - 2 Var(p_in) = (N + 2)/2 · H_N - 3N/2`.
-/

namespace PhotonicMesh

/-- Rational harmonic number `H_n = ∑_{j=1}^{n} 1/j`. -/
def harm : ℕ → ℚ
  | 0 => 0
  | n + 1 => harm n + 1 / ((n : ℚ) + 1)

lemma harm_zero : harm 0 = 0 := rfl

lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℚ) + 1) := rfl

/-- Exact closed-form Reck harmonic profile `p(N, j) = (3N-1)/4 - H_N/2 - (j - H_j)/2` for `j < N`, `0` otherwise. -/
def reckHarmProfile (N j : ℕ) : ℚ :=
  if j < N then
    (3 * (N : ℚ) - 1) / 4 - harm N / 2 - ((j : ℚ) - harm j) / 2
  else 0

/-- One gate step of the bottom-up Reck common-mode sweep at mode `c` (`k = c + 1`):
    returns `(updated_vec, cross_increment)`. -/
def reckGateStep (c : ℕ) (v : ℕ → ℚ) : (ℕ → ℚ) × ℚ :=
  let bar : ℚ := 1 / ((c : ℚ) + 2)
  let cross : ℚ := ((c : ℚ) + 1) / ((c : ℚ) + 2)
  let a := v c
  let b := v (c + 1)
  let v' : ℕ → ℚ := fun j =>
    if j = c then bar * a + cross * b + 1 / 2
    else if j = c + 1 then cross * a + bar * b + 1 / 2
    else v j
  (v', (a + b) / 2)

/-- Descending sweep of a single Reck diagonal over gates `c = m, m-1, ..., 0`:
    returns `(final_vec, diagonal_cross_sum)`. -/
def reckDiagSweep : ℕ → (ℕ → ℚ) → (ℕ → ℚ) × ℚ
  | 0, v => reckGateStep 0 v
  | m + 1, v =>
      let (v1, inc1) := reckGateStep (m + 1) v
      let (v2, inc2) := reckDiagSweep m v1
      (v2, inc1 + inc2)

/-- Full Reck Markov state built bottom-up over diagonals `r = 1, ..., N-1`:
    returns `(p_out_vec, total_E_tr2)` where `total_E_tr2 = M/2 + 2 * cross_sum`. -/
def reckState : ℕ → (ℕ → ℚ) × ℚ
  | 0 => (fun _ => 0, 0)
  | 1 => (fun _ => 0, 0)
  | n + 2 =>
      -- Going from N = n + 1 to N + 1 = n + 2 adds diagonal of length n + 1 (gates c = n down to 0)
      let (vPrev, trPrev) := reckState (n + 1)
      let (vNext, crossDiag) := reckDiagSweep n vPrev
      (vNext, trPrev + ((n : ℚ) + 1) / 2 + 2 * crossDiag)

/-- Exact intermediate vector during the descending sweep of diagonal `N` (gates `N-1` down to `0`),
    right BEFORE applying gate `c` (`c ≤ N - 1`, `N ≥ 1`):
    - `j < c` (and `j = c`): still `reckHarmProfile N j`
    - `j = c + 1`: carry `reckHarmProfile (N + 1) (c + 1) - (c + 1) * (N + 3) / (4 * (N + 1))`
      (which equals `0` when `c + 1 = N`!)
    - `j > c + 1`: already finalized at `reckHarmProfile (N + 1) j`! -/
def reckSweepMid (N c j : ℕ) : ℚ :=
  if j ≤ c then
    reckHarmProfile N j
  else if j = c + 1 then
    if c + 1 = N then 0
    else reckHarmProfile (N + 1) (c + 1) - ((c : ℚ) + 1) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1))
  else
    reckHarmProfile (N + 1) j

/-- At the start of diagonal `N` (`c = N - 1`), `reckSweepMid N (N - 1) = reckHarmProfile N`. -/
private lemma reckSweepMid_start (N : ℕ) (hN : 1 ≤ N) :
    reckSweepMid N (N - 1) = reckHarmProfile N := by
  funext j
  unfold reckSweepMid reckHarmProfile
  by_cases hj : j ≤ N - 1
  · have hlt : j < N := by omega
    simp [hj, hlt]
  · by_cases hjN : j = N - 1 + 1
    · have hnotlt : ¬ (j < N) := by omega
      have hEq : N - 1 + 1 = N := by omega
      simp [hj, hjN, hEq, hnotlt]
    · have hnotlt : ¬ (j < N) := by omega
      have hnotlt1 : ¬ (j < N + 1) := by omega
      simp [hj, hjN, hnotlt, hnotlt1]

/-- Key identity: the carry formula at `c + 1 = N` vanishes identically! -/
private lemma reck_carry_at_top (N : ℕ) :
    reckHarmProfile (N + 1) N - (N : ℚ) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)) = 0 := by
  unfold reckHarmProfile
  have hlt : N < N + 1 := Nat.lt_succ_self N
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  simp only [hlt, ↓reduceIte, harm_succ]
  push_cast
  field_simp [hne]
  ring

/-- Unified form of the carry at `c + 1` for ALL `c < N`. -/
private lemma reckSweepMid_at_succ (N c : ℕ) (hc : c < N) :
    reckSweepMid N c (c + 1) =
      reckHarmProfile (N + 1) (c + 1) - ((c : ℚ) + 1) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)) := by
  unfold reckSweepMid
  have hnotle : ¬ (c + 1 ≤ c) := by omega
  simp only [hnotle, ↓reduceIte]
  by_cases htop : c + 1 = N
  · rw [if_pos htop]
    have hcast : ((c : ℚ) + 1) = (N : ℚ) := by exact_mod_cast htop
    rw [htop, hcast, reck_carry_at_top]
  · rw [if_neg htop]

/-- Single gate step `c` (`1 ≤ c < N`) maps `reckSweepMid N c` to `reckSweepMid N (c - 1)`
    with exact cross increment `(p(N, c) + p(N+1, c+1) - (c+1)(N+3)/(4(N+1))) / 2`! -/
private lemma reckGateStep_mid (N c : ℕ) (hc1 : 1 ≤ c) (hcN : c < N) :
    (reckGateStep c (reckSweepMid N c)).1 = reckSweepMid N (c - 1) := by
  funext j
  have hden1 : (c : ℚ) + 2 ≠ 0 := by positivity
  have hden2 : (c : ℚ) + 1 ≠ 0 := by positivity
  have hdenN : (N : ℚ) + 1 ≠ 0 := by positivity
  have hva : reckSweepMid N c c =
      (3 * (N : ℚ) - 1) / 4 - harm N / 2 - ((c : ℚ) - harm c) / 2 := by
    unfold reckSweepMid reckHarmProfile
    simp [hcN]
  have hvb : reckSweepMid N c (c + 1) =
      (3 * ((N : ℚ) + 1) - 1) / 4 - (harm N + 1 / ((N : ℚ) + 1)) / 2
        - (((c : ℚ) + 1) - (harm c + 1 / ((c : ℚ) + 1))) / 2
        - ((c : ℚ) + 1) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)) := by
    rw [reckSweepMid_at_succ N c hcN]
    unfold reckHarmProfile
    have hlt : c + 1 < N + 1 := by omega
    simp only [hlt, ↓reduceIte, harm_succ]
    push_cast
    ring
  unfold reckGateStep
  dsimp only
  by_cases hjc : j = c
  · rw [hjc, if_pos rfl, hva, hvb]
    have hc_eq : c = (c - 1) + 1 := by omega
    have hcm1 : c - 1 < N := by omega
    have hcarry := reckSweepMid_at_succ N (c - 1) hcm1
    rw [← hc_eq] at hcarry
    rw [hcarry]
    unfold reckHarmProfile
    have hlt : c < N + 1 := by omega
    have hcast : ((c - 1 : ℕ) : ℚ) + 1 = (c : ℚ) := by exact_mod_cast hc_eq.symm
    simp only [hlt, ↓reduceIte, harm_succ, hcast]
    push_cast
    field_simp [hden1, hden2, hdenN]
    ring
  · by_cases hjc1 : j = c + 1
    · rw [hjc1, if_neg (by omega), if_pos rfl, hva, hvb]
      unfold reckSweepMid reckHarmProfile
      have hnotle : ¬ (c + 1 ≤ c - 1) := by omega
      have hnotmid : c + 1 ≠ c - 1 + 1 := by omega
      have hlt : c + 1 < N + 1 := by omega
      simp only [hnotle, hnotmid, hlt, ↓reduceIte, harm_succ]
      push_cast
      field_simp [hden1, hden2, hdenN]
      ring
    · rw [if_neg hjc, if_neg hjc1]
      unfold reckSweepMid
      by_cases hle : j ≤ c - 1
      · have hle' : j ≤ c := by omega
        simp [hle, hle']
      · have hnotle : ¬ (j ≤ c) := by omega
        have hnotmid : j ≠ c - 1 + 1 := by omega
        simp [hle, hnotle, hjc1, hnotmid]

/-- Final gate `c = 0` maps `reckSweepMid N 0` directly to `reckHarmProfile (N + 1)`! -/
private lemma reckGateStep_zero (N : ℕ) (hN : 1 ≤ N) :
    (reckGateStep 0 (reckSweepMid N 0)).1 = reckHarmProfile (N + 1) := by
  funext j
  have hdenN : (N : ℚ) + 1 ≠ 0 := by positivity
  have hva : reckSweepMid N 0 0 = (3 * (N : ℚ) - 1) / 4 - harm N / 2 := by
    unfold reckSweepMid reckHarmProfile
    have hpos : 0 < N := by omega
    simp [hpos, harm_zero]
  have hvb : reckSweepMid N 0 1 =
      (3 * ((N : ℚ) + 1) - 1) / 4 - (harm N + 1 / ((N : ℚ) + 1)) / 2
        - ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)) := by
    rw [reckSweepMid_at_succ N 0 hN]
    unfold reckHarmProfile
    have hlt : 1 < N + 1 := by omega
    simp only [hlt, ↓reduceIte, harm_succ, harm_zero]
    push_cast
    ring
  unfold reckGateStep
  dsimp only
  by_cases hj0 : j = 0
  · rw [hj0, if_pos rfl, hva, hvb]
    unfold reckHarmProfile
    have hlt : 0 < N + 1 := Nat.succ_pos N
    simp only [hlt, ↓reduceIte, harm_succ, harm_zero]
    push_cast
    field_simp [hdenN]
    ring
  · by_cases hj1 : j = 1
    · rw [hj1, if_neg (by omega), if_pos rfl, hva, hvb]
      unfold reckHarmProfile
      have hlt : 1 < N + 1 := by omega
      simp only [hlt, ↓reduceIte, harm_succ, harm_zero]
      push_cast
      field_simp [hdenN]
      ring
    · rw [if_neg hj0, if_neg hj1]
      unfold reckSweepMid
      have hnotle : ¬ (j ≤ 0) := by omega
      simp [hnotle, hj1]

/-- Exact cross-sum increment of gate `c` during diagonal `N`. -/
private def diagGateCross (N c : ℕ) : ℚ :=
  ((3 * (N : ℚ) - 1) / 4 - harm N / 2 - ((c : ℚ) - harm c) / 2
   + ((3 * ((N : ℚ) + 1) - 1) / 4 - (harm N + 1 / ((N : ℚ) + 1)) / 2
      - (((c : ℚ) + 1) - (harm c + 1 / ((c : ℚ) + 1))) / 2
      - ((c : ℚ) + 1) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)))) / 2

private lemma reckGateStep_cross (N c : ℕ) (hcN : c < N) :
    (reckGateStep c (reckSweepMid N c)).2 = diagGateCross N c := by
  unfold reckGateStep diagGateCross
  dsimp only
  have hva : reckSweepMid N c c =
      (3 * (N : ℚ) - 1) / 4 - harm N / 2 - ((c : ℚ) - harm c) / 2 := by
    unfold reckSweepMid reckHarmProfile; simp [hcN]
  have hvb : reckSweepMid N c (c + 1) =
      (3 * ((N : ℚ) + 1) - 1) / 4 - (harm N + 1 / ((N : ℚ) + 1)) / 2
        - (((c : ℚ) + 1) - (harm c + 1 / ((c : ℚ) + 1))) / 2
        - ((c : ℚ) + 1) * ((N : ℚ) + 3) / (4 * ((N : ℚ) + 1)) := by
    rw [reckSweepMid_at_succ N c hcN]
    unfold reckHarmProfile
    have hlt : c + 1 < N + 1 := by omega
    simp only [hlt, ↓reduceIte, harm_succ]
    push_cast
    ring
  rw [hva, hvb]

/-- Inner induction for `reckDiagSweep`: yields both `reckHarmProfile (N + 1)` and exact sum of `diagGateCross`. -/
private lemma reckDiagSweep_mid (N : ℕ) (hN : 1 ≤ N) :
    ∀ c, c < N →
      (reckDiagSweep c (reckSweepMid N c)).1 = reckHarmProfile (N + 1) ∧
      (reckDiagSweep c (reckSweepMid N c)).2 = ∑ j ∈ Finset.range (c + 1), diagGateCross N j
  | 0, hc => by
      refine ⟨?_, ?_⟩
      · simpa [reckDiagSweep] using reckGateStep_zero N hN
      · simpa [reckDiagSweep] using reckGateStep_cross N 0 hc
  | c + 1, hc => by
      have hstep_v := reckGateStep_mid N (c + 1) (by omega) hc
      have hstep_c := reckGateStep_cross N (c + 1) hc
      have ih := reckDiagSweep_mid N hN c (by omega)
      unfold reckDiagSweep
      simp only [Nat.add_sub_cancel] at hstep_v
      rw [show reckGateStep (c + 1) (reckSweepMid N (c + 1)) =
            ((reckGateStep (c + 1) (reckSweepMid N (c + 1))).1,
             (reckGateStep (c + 1) (reckSweepMid N (c + 1))).2) from rfl]
      rw [hstep_v, hstep_c]
      dsimp only
      refine ⟨ih.1, ?_⟩
      rw [ih.2, Finset.sum_range_succ (diagGateCross N) (c + 1), add_comm]

-- Elementary harmonic summation identities needed for exact closed forms:

/-- `∑_{j=0}^{n-1} H_j = n H_n - n`. -/
theorem sum_harm (n : ℕ) :
    ∑ j ∈ Finset.range n, harm j = (n : ℚ) * harm n - (n : ℚ) := by
  induction n with
  | zero => simp [harm_zero]
  | succ k ih =>
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_range_succ, ih, harm_succ]
      push_cast
      field_simp [hne]
      ring

/-- `∑_{j=0}^{n-1} j = n(n-1)/2`. -/
lemma sum_id_rat (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{j=0}^{n-1} j² = n(n-1)(2n-1)/6`. -/
lemma sum_sq_rat (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{j=0}^{n-1} 1/(j+1) = H_n`. -/
lemma sum_inv_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / ((j : ℚ) + 1)) = harm n := by
  induction n with
  | zero => simp [harm_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih, harm_succ]

/-- `∑_{j=0}^{n-1} j H_j = (n(n-1)/2) H_n - n(n-1)/4`. -/
theorem sum_id_mul_harm (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℚ) * harm j =
      ((n : ℚ) * ((n : ℚ) - 1) / 2) * harm n - (n : ℚ) * ((n : ℚ) - 1) / 4 := by
  induction n with
  | zero => simp [harm_zero]
  | succ k ih =>
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_range_succ, ih, harm_succ]
      push_cast
      field_simp [hne]
      ring

/-- `∑_{j=0}^{n-1} H_j² = n H_n² - (2n + 1) H_n + 2n`?
    Wait: check `n = 1`: `H_0² = 0`, RHS `1*1 - 3*1 + 2 = 0`!
    Check `n = 2`: `0 + 1 = 1`, RHS `2*(9/4) - 5*(3/2) + 4 = 9/2 - 15/2 + 4 = 1`!
    Check `n = 3`: `0 + 1 + 9/4 = 13/4`, RHS `3*(121/36) - 7*(11/6) + 6 = 121/12 - 154/12 + 72/12 = 39/12 = 13/4`!
    EXACT!! -/
theorem sum_harm_sq (n : ℕ) :
    ∑ j ∈ Finset.range n, harm j ^ 2 =
      (n : ℚ) * harm n ^ 2 - (2 * (n : ℚ) + 1) * harm n + 2 * (n : ℚ) := by
  induction n with
  | zero => simp [harm_zero]
  | succ k ih =>
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_range_succ, ih, harm_succ]
      push_cast
      field_simp [hne]
      ring

/-- **Exact Harmonic-Square Variance Cancellation Identity**:
    The `N H_N²` and `-2N H_N` terms cancel identically!
    `∑_{j=0}^{N-1} H_j² - (1/N)(∑_{j=0}^{N-1} H_j)² = N - H_N` for every `N ≥ 1`. -/
theorem harmonic_sq_variance_cancel {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, harm j ^ 2) - (∑ j ∈ Finset.range N, harm j) ^ 2 / (N : ℚ) =
      (N : ℚ) - harm N := by
  have hne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_harm_sq, sum_harm]
  field_simp [hne]
  ring

/-- Closed form of the total diagonal cross sum `∑_{c=0}^{N-1} diagGateCross N c`. -/
private lemma sum_diagGateCross (N : ℕ) :
    ∑ c ∈ Finset.range N, diagGateCross N c =
      (4 * harm N * ((N : ℚ) + 1) + 7 * (N : ℚ) ^ 3 - 2 * (N : ℚ) ^ 2 - 13 * (N : ℚ)) /
        (16 * ((N : ℚ) + 1)) := by
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  have hpt : ∀ c ∈ Finset.range N,
      diagGateCross N c =
        (-2 * harm N * ((N : ℚ) + 1) + 3 * (N : ℚ) ^ 2 + 2 * (N : ℚ) - 3) / (4 * ((N : ℚ) + 1))
        + (-(5 * (N : ℚ) + 7) / (8 * ((N : ℚ) + 1))) * (c : ℚ)
        + (1 / 2) * harm c
        + (1 / 4) * (1 / ((c : ℚ) + 1)) := by
    intro c _
    unfold diagGateCross
    have hc : (c : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hne, hc]
    ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_id_rat, sum_harm, sum_inv_succ]
  field_simp [hne]
  ring

/-- Closed form of `reckEtr2 N = E_Reck^π(N) + M² / N` (for all `N ≥ 1`). -/
def reckEtr2Exact (N : ℕ) : ℚ :=
  (7 * (N : ℚ) ^ 3 - 18 * (N : ℚ) ^ 2 - 13 * (N : ℚ)) / 24 + ((N : ℚ) + 1) / 2 * harm N

/-- **Theorems 2(b) & 4(b) (Exact Finite-N Reck Profile & Trace-Squared)**:
    For every `N ≥ 1`:
    1. `(reckState N).1 = reckHarmProfile N` (exact harmonic port profile!)
    2. `(reckState N).2 = reckEtr2Exact N` (exact trace-squared!) -/
theorem reckState_exact :
    ∀ N : ℕ, 1 ≤ N →
      (reckState N).1 = reckHarmProfile N ∧ (reckState N).2 = reckEtr2Exact N
  | 0, h => by omega
  | 1, _ => by
      constructor
      · funext j
        unfold reckState reckHarmProfile
        by_cases hj : j < 1
        · have hj0 : j = 0 := by omega
          subst hj0
          simp [harm_succ, harm_zero]
          ring
        · simp [hj]
      · unfold reckState reckEtr2Exact
        simp [harm_succ, harm_zero]
        ring
  | n + 2, _ => by
      have ih := reckState_exact (n + 1) (by omega)
      unfold reckState
      rw [show reckState (n + 1) = ((reckState (n + 1)).1, (reckState (n + 1)).2) from rfl]
      rw [ih.1, ih.2]
      have hstart : reckHarmProfile (n + 1) = reckSweepMid (n + 1) n := by
        simpa using (reckSweepMid_start (n + 1) (by omega)).symm
      rw [hstart]
      have hsw := reckDiagSweep_mid (n + 1) (by omega) n (Nat.lt_succ_self n)
      dsimp only
      refine ⟨hsw.1, ?_⟩
      rw [hsw.2, sum_diagGateCross (n + 1)]
      unfold reckEtr2Exact
      have hne1 : ((n : ℚ) + 1) + 1 ≠ 0 := by positivity
      rw [harm_succ (n + 1)]
      push_cast
      field_simp [hne1]
      ring

/-- Exact uncalibrated Reck common-mode error `E_Reck^π(N) = Tr(S²) - M²/N` for `N ≥ 1`. -/
def reckEpi (N : ℕ) : ℚ :=
  let M : ℚ := (N : ℚ) * ((N : ℚ) - 1) / 2
  (reckState N).2 - M ^ 2 / (N : ℚ)

/-- **Exact Finite-N Uncalibrated Reck Common-Mode Formula**:
    For EVERY `N ≥ 1`:
    `E_Reck^π(N) = N³/24 - N²/4 - 19N/24 + ((N + 1)/2) H_N`. -/
theorem reck_Epi_closed_form {N : ℕ} (hN : 1 ≤ N) :
    reckEpi N =
      (N : ℚ) ^ 3 / 24 - (N : ℚ) ^ 2 / 4 - 19 * (N : ℚ) / 24 + ((N : ℚ) + 1) / 2 * harm N := by
  have hne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold reckEpi
  rw [(reckState_exact N hN).2]
  unfold reckEtr2Exact
  field_simp [hne]
  ring

/-- **Exact Variance of the Reck Harmonic Port Screen**:
    For EVERY `N ≥ 1`:
    `∑_{j=0}^{N-1} (p_in^{Reck,π}(j) - (N-1)/2)² = N³/48 - N²/8 + 17N/48 - H_N/4`. -/
theorem reck_port_var_closed_form {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (reckHarmProfile N j - ((N : ℚ) - 1) / 2) ^ 2 =
      (N : ℚ) ^ 3 / 48 - (N : ℚ) ^ 2 / 8 + 17 * (N : ℚ) / 48 - harm N / 4 := by
  have hne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ j ∈ Finset.range N,
      (reckHarmProfile N j - ((N : ℚ) - 1) / 2) ^ 2 =
        (((N : ℚ) + 1) / 4 - harm N / 2) ^ 2
        - (((N : ℚ) + 1) / 4 - harm N / 2) * (j : ℚ)
        + (((N : ℚ) + 1) / 4 - harm N / 2) * harm j
        + (1 / 4) * (j : ℚ) ^ 2
        - (1 / 2) * ((j : ℚ) * harm j)
        + (1 / 4) * harm j ^ 2 := by
    intro j hj
    have hlt : j < N := Finset.mem_range.mp hj
    unfold reckHarmProfile
    rw [if_pos hlt]
    ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    sum_id_rat, sum_sq_rat, sum_harm, sum_id_mul_harm, sum_harm_sq]
  ring

/-- **Exact Port-Compensated Reck Common-Mode Residual**:
    Applying the fixed, `U`-independent `2N`-shifter harmonic port screen collapses Reck's
    cubic `N³/24` blowup to the exact closed form `((N + 2)/2) H_N - 3N/2 = Θ(N ln N)`! -/
theorem reck_Eport_closed_form {N : ℕ} (hN : 1 ≤ N) :
    reckEpi N - 2 * (∑ j ∈ Finset.range N, (reckHarmProfile N j - ((N : ℚ) - 1) / 2) ^ 2) =
      ((N : ℚ) + 2) / 2 * harm N - 3 * (N : ℚ) / 2 := by
  rw [reck_Epi_closed_form hN, reck_port_var_closed_form hN]
  ring

end PhotonicMesh
