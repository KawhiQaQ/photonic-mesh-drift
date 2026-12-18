import Mathlib

/-!
# Unified Integrable α-Diamond Law for MZI Markov Chains

We prove the exact integrable closed-form invariant for the 1-parameter family of
brick-wall Markov chains with linear Russell weights `k(p) = α (p + 1)` (`α > 0`):
- `α = 1`: Reck triangular mesh (`k = p + 1`)
- `α = 2`: Clements causal boundary diamond (`k = 2(p + 1)`)

Main theorem (`diamondState_return_prob`):
Starting from `e₀ = δ_{j,0}`, after `r` diagonal sweeps `M₀ M₁ ⋯ M_{r-1}`,
the exact return probability to mode `0` is `1 / (α * r + 1)` for every positive rational `α` and natural `r`.
-/

namespace PhotonicMesh

/-- Single 2-mode Markov transition gate on modes `(p, p+1)` with parameter `k`. -/
def applyGate (k : ℚ) (p : ℕ) (v : ℕ → ℚ) : ℕ → ℚ :=
  fun i =>
    if i = p then (1 / (k + 1)) * v p + (k / (k + 1)) * v (p + 1)
    else if i = p + 1 then (k / (k + 1)) * v p + (1 / (k + 1)) * v (p + 1)
    else v i

/-- Descending diagonal sweep `M₀ ∘ M₁ ∘ ⋯ ∘ M_m` with linear weights `k(p) = α * (p + 1)`. -/
def sweepDown (α : ℚ) : ℕ → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, v => applyGate (α * 1) 0 v
  | m + 1, v => sweepDown α m (applyGate (α * (m + 2)) (m + 1) v)

/-- State after `r` diagonal sweeps starting from the boundary delta vector `e₀`. -/
def diamondState (α : ℚ) : ℕ → (ℕ → ℚ)
  | 0 => fun j => if j = 0 then 1 else 0
  | r + 1 => sweepDown α r (diamondState α r)

/-- Falling product `∏_{s = a}^{b} (α * s + 1)` encoded via `Finset.Icc`. -/
def alphaProd (α : ℚ) (a b : ℕ) : ℚ :=
  ∏ s ∈ Finset.Icc a b, (α * (s : ℚ) + 1)

/-- Exact closed-form state after `r` diagonals (`r ≥ 0`). -/
def exactDiamond (α : ℚ) (r j : ℕ) : ℚ :=
  if j < r then
    ((Nat.factorial r : ℚ) / (Nat.factorial (r - j) : ℚ)) *
      (α ^ j / alphaProd α (r - j) r)
  else if j = r then
    (Nat.factorial r : ℚ) * (α ^ r / alphaProd α 1 r)
  else
    0

/-- Intermediate carry profile during the descending sweep of diagonal `r` (after applying
    gates `r, r-1, ..., p+1`, right before applying gate `p`). -/
def sweepMid (α : ℚ) (r p j : ℕ) : ℚ :=
  if j ≤ p then
    exactDiamond α r j
  else if j = p + 1 then
    ((Nat.factorial r : ℚ) / (Nat.factorial (r - p - 1) : ℚ)) *
      (α ^ (p + 1) / alphaProd α (r - p) (r + 1))
  else
    exactDiamond α (r + 1) j

private lemma alphaProd_pos {α : ℚ} (hα : 0 < α) (a b : ℕ) : 0 < alphaProd α a b := by
  unfold alphaProd
  apply Finset.prod_pos
  intro s _
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  linarith [mul_nonneg hα.le hs]

private lemma alphaProd_ne_zero {α : ℚ} (hα : 0 < α) (a b : ℕ) : alphaProd α a b ≠ 0 :=
  ne_of_gt (alphaProd_pos hα a b)

private lemma alphaProd_insert_right {α : ℚ} {a b : ℕ} (hab : a ≤ b + 1) :
    alphaProd α a (b + 1) = alphaProd α a b * (α * ((b + 1 : ℕ) : ℚ) + 1) := by
  unfold alphaProd
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert]
  · ring
  · simp

private lemma alphaProd_insert_left {α : ℚ} {a b : ℕ} (hab : a ≤ b) :
    alphaProd α a b = (α * (a : ℚ) + 1) * alphaProd α (a + 1) b := by
  unfold alphaProd
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert]
  simp

private lemma alphaProd_empty {α : ℚ} {a b : ℕ} (h : b < a) : alphaProd α a b = 1 := by
  unfold alphaProd
  have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
  rw [this, Finset.prod_empty]

/-- Step 0 of diagonal `r ≥ 1`: applying the outermost gate `p = r` produces `sweepMid α r (r - 1)`. -/
private lemma applyGate_outermost {α : ℚ} (hα : 0 < α) (r : ℕ) (hr : 1 ≤ r) :
    applyGate (α * (r + 1 : ℕ)) r (exactDiamond α r) = sweepMid α r (r - 1) := by
  funext j
  have hden : α * ((r + 1 : ℕ) : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ (r + 1 : ℕ) := Nat.cast_nonneg _
    linarith [mul_nonneg hα.le this]
  have hprod : alphaProd α 1 (r + 1) = alphaProd α 1 r * (α * ((r + 1 : ℕ) : ℚ) + 1) :=
    alphaProd_insert_right (by omega)
  have hp1 : alphaProd α 1 r ≠ 0 := alphaProd_ne_zero hα 1 r
  unfold applyGate sweepMid
  by_cases hjr : j = r
  · rw [hjr]
    have hnotle : ¬ (r ≤ r - 1) := by omega
    have heq : r = r - 1 + 1 := by omega
    have hsub1 : r - (r - 1) = 1 := by omega
    have hsub2 : r - (r - 1) - 1 = 0 := by omega
    rw [if_pos rfl, if_neg hnotle, if_pos heq, hsub2, hsub1, ← heq]
    have hv0 : exactDiamond α r r = (Nat.factorial r : ℚ) * (α ^ r / alphaProd α 1 r) := by
      unfold exactDiamond; simp
    have hv1 : exactDiamond α r (r + 1) = 0 := by
      unfold exactDiamond; simp
    rw [hv0, hv1, hprod]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    field_simp [hden, hp1]
    ring
  · by_cases hjr1 : j = r + 1
    · rw [hjr1]
      have hne : r + 1 ≠ r := by omega
      have hnotle : ¬ (r + 1 ≤ r - 1) := by omega
      have hnotmid : r + 1 ≠ r - 1 + 1 := by omega
      simp only [hne, ↓reduceIte, hnotle, hnotmid]
      have hv0 : exactDiamond α r r = (Nat.factorial r : ℚ) * (α ^ r / alphaProd α 1 r) := by
        unfold exactDiamond; simp
      have hv1 : exactDiamond α r (r + 1) = 0 := by
        unfold exactDiamond; simp
      have hv_new : exactDiamond α (r + 1) (r + 1) =
          (Nat.factorial (r + 1) : ℚ) * (α ^ (r + 1) / alphaProd α 1 (r + 1)) := by
        unfold exactDiamond; simp
      rw [hv0, hv1, hv_new, hprod, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [hden, hp1]
      ring
    · simp only [hjr, hjr1, ↓reduceIte]
      by_cases hle : j ≤ r - 1
      · simp [hle]
      · have hnotmid : j ≠ r - 1 + 1 := by omega
        simp only [hle, hnotmid, ↓reduceIte]
        unfold exactDiamond
        have h1 : ¬ (j < r) := by omega
        have h2 : ¬ (j < r + 1) := by omega
        simp [h1, h2, hjr, hjr1]

/-- Key algebraic step of the descending sweep (`1 ≤ p < r`):
    applying gate `p` to `sweepMid α r p` yields `sweepMid α r (p - 1)`. -/
private lemma applyGate_step_inner {α : ℚ} (hα : 0 < α) {r p : ℕ} (hp1 : 1 ≤ p) (hpr : p < r) :
    applyGate (α * (p + 1 : ℕ)) p (sweepMid α r p) = sweepMid α r (p - 1) := by
  funext j
  have hden : α * ((p + 1 : ℕ) : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ (p + 1 : ℕ) := Nat.cast_nonneg _
    linarith [mul_nonneg hα.le this]
  have hp_left : alphaProd α (r - p) (r + 1) =
      alphaProd α (r - p) r * (α * ((r + 1 : ℕ) : ℚ) + 1) :=
    alphaProd_insert_right (by omega)
  have hp_split : alphaProd α (r - p) (r + 1) =
      (α * ((r - p : ℕ) : ℚ) + 1) * alphaProd α (r - p + 1) (r + 1) :=
    alphaProd_insert_left (by omega)
  have hne1 : alphaProd α (r - p) r ≠ 0 := alphaProd_ne_zero hα (r - p) r
  have hne2 : alphaProd α (r - p + 1) (r + 1) ≠ 0 := alphaProd_ne_zero hα (r - p + 1) (r + 1)
  have hne_rhs : α * ((r - p : ℕ) : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ (r - p : ℕ) := Nat.cast_nonneg _
    linarith [mul_nonneg hα.le this]
  have hne_r1 : α * ((r + 1 : ℕ) : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ (r + 1 : ℕ) := Nat.cast_nonneg _
    linarith [mul_nonneg hα.le this]
  have hfac_ne : (Nat.factorial (r - p - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrmp_ne : ((r - p : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hfac_rel : (Nat.factorial (r - p) : ℚ) = ((r - p : ℕ) : ℚ) * (Nat.factorial (r - p - 1) : ℚ) := by
    have hsub : r - p - 1 + 1 = r - p := by omega
    have hfac := Nat.factorial_succ (r - p - 1)
    rw [hsub] at hfac
    exact_mod_cast hfac
  have hsub_eq : r - (p - 1) = r - p + 1 := by omega
  have hfac_rel2 : (Nat.factorial (r - p + 1 - 1) : ℚ) = (Nat.factorial (r - p) : ℚ) := by
    rw [Nat.add_sub_cancel]
  have hvp : sweepMid α r p p =
      ((Nat.factorial r : ℚ) / (Nat.factorial (r - p) : ℚ)) *
        (α ^ p / alphaProd α (r - p) r) := by
    unfold sweepMid exactDiamond
    simp [hpr]
  have hvp1 : sweepMid α r p (p + 1) =
      ((Nat.factorial r : ℚ) / (Nat.factorial (r - p - 1) : ℚ)) *
        (α ^ (p + 1) / alphaProd α (r - p) (r + 1)) := by
    unfold sweepMid
    have hnot : ¬ (p + 1 ≤ p) := by omega
    simp [hnot]
  have hrp_cast : ((r - p : ℕ) : ℚ) = (r : ℚ) - (p : ℚ) := Nat.cast_sub hpr.le
  have hrmp_sub : (r : ℚ) - (p : ℚ) ≠ 0 := by rw [← hrp_cast]; exact hrmp_ne
  have hne_rhs_sub : α * ((r : ℚ) - (p : ℚ)) + 1 ≠ 0 := by rw [← hrp_cast]; exact hne_rhs
  have hden_sub : α * ((p : ℚ) + 1) + 1 ≠ 0 := by exact_mod_cast hden
  have hne_r1_sub : α * ((r : ℚ) + 1) + 1 ≠ 0 := by exact_mod_cast hne_r1
  unfold applyGate
  by_cases hjp : j = p
  · rw [hjp]
    rw [if_pos rfl, hvp, hvp1]
    unfold sweepMid
    have hnotle : ¬ (p ≤ p - 1) := by omega
    have heq : p = p - 1 + 1 := by omega
    rw [if_neg hnotle, if_pos heq, hsub_eq, hfac_rel2, ← heq, hfac_rel, hp_split]
    have hdiv_prod : alphaProd α (r - p) r =
        (α * ((r - p : ℕ) : ℚ) + 1) * alphaProd α (r - p + 1) (r + 1) / (α * ((r + 1 : ℕ) : ℚ) + 1) := by
      rw [eq_div_iff hne_r1, ← hp_left, hp_split]
    rw [hdiv_prod, pow_succ]
    push_cast
    rw [hrp_cast]
    field_simp [hden_sub, hne2, hne_rhs_sub, hne_r1_sub, hfac_ne, hrmp_sub]
    ring
  · by_cases hjp1 : j = p + 1
    · rw [hjp1]
      have hne_p : p + 1 ≠ p := by omega
      simp only [hne_p, ↓reduceIte]
      rw [hvp, hvp1]
      unfold sweepMid
      have hnotle : ¬ (p + 1 ≤ p - 1) := by omega
      have hnotmid : p + 1 ≠ p - 1 + 1 := by omega
      simp only [hnotle, hnotmid, ↓reduceIte]
      unfold exactDiamond
      have hlt : p + 1 < r + 1 := by omega
      simp only [hlt, ↓reduceIte]
      have hsub_r1 : r + 1 - (p + 1) = r - p := by omega
      rw [hsub_r1, hp_left, hfac_rel, Nat.factorial_succ, pow_succ]
      push_cast
      rw [hrp_cast]
      field_simp [hden_sub, hne1, hne_r1_sub, hfac_ne, hrmp_sub]
      ring
    · simp only [hjp, hjp1, ↓reduceIte]
      unfold sweepMid
      by_cases hle : j ≤ p - 1
      · have hle' : j ≤ p := by omega
        simp [hle, hle']
      · have hnot1 : ¬ (j ≤ p) := by omega
        have hnot3 : j ≠ p - 1 + 1 := by omega
        simp [hle, hnot1, hjp1, hnot3]

/-- Final step `p = 0` of the descending sweep (`r ≥ 1`):
    applying gate `0` to `sweepMid α r 0` yields `exactDiamond α (r + 1)`. -/
private lemma applyGate_step_zero {α : ℚ} (hα : 0 < α) {r : ℕ} (hr : 1 ≤ r) :
    applyGate (α * 1) 0 (sweepMid α r 0) = exactDiamond α (r + 1) := by
  funext j
  have hden : α * 1 + 1 ≠ 0 := by linarith
  have hp_left : alphaProd α r (r + 1) = alphaProd α r r * (α * ((r + 1 : ℕ) : ℚ) + 1) :=
    alphaProd_insert_right (by omega)
  have hp_single : alphaProd α r r = α * (r : ℚ) + 1 := by
    unfold alphaProd; simp
  have hp_r1 : alphaProd α (r + 1) (r + 1) = α * ((r + 1 : ℕ) : ℚ) + 1 := by
    unfold alphaProd; simp
  have hne_r : α * (r : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    linarith [mul_nonneg hα.le this]
  have hne_r1 : α * ((r + 1 : ℕ) : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) ≤ (r + 1 : ℕ) := Nat.cast_nonneg _
    linarith [mul_nonneg hα.le this]
  have hfac_ne : (Nat.factorial (r - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_rel : (Nat.factorial r : ℚ) = (r : ℚ) * (Nat.factorial (r - 1) : ℚ) := by
    have hsub : r - 1 + 1 = r := by omega
    have hfac := Nat.factorial_succ (r - 1)
    rw [hsub] at hfac
    exact_mod_cast hfac
  have hv0 : sweepMid α r 0 0 = 1 / (α * (r : ℚ) + 1) := by
    unfold sweepMid exactDiamond
    have hrpos : 0 < r := by omega
    have hfacr : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp [hrpos, hp_single, div_self hfacr]
  have hv1 : sweepMid α r 0 1 =
      (r : ℚ) * (α / ((α * (r : ℚ) + 1) * (α * ((r + 1 : ℕ) : ℚ) + 1))) := by
    unfold sweepMid
    have h10 : ¬ (1 ≤ 0) := by omega
    rw [if_neg h10, if_pos rfl, Nat.sub_zero, pow_one, hp_left, hp_single, hfac_rel]
    field_simp [hfac_ne, hne_r, hne_r1]
  unfold applyGate
  by_cases hj0 : j = 0
  · rw [hj0]
    simp only [↓reduceIte]
    rw [hv0, hv1]
    unfold exactDiamond
    have hpos : 0 < r + 1 := by omega
    have hfacr1 : (Nat.factorial (r + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [hpos, ↓reduceIte, Nat.sub_zero, pow_zero, hp_r1, div_self hfacr1, one_mul]
    push_cast
    field_simp [hden, hne_r, hne_r1]
    ring
  · by_cases hj1 : j = 1
    · rw [hj1]
      simp only [one_ne_zero, ↓reduceIte]
      rw [hv0, hv1]
      unfold exactDiamond
      have hlt : 1 < r + 1 := by omega
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, pow_one]
      rw [hp_left, hp_single, Nat.factorial_succ]
      have hfacr : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      push_cast
      field_simp [hden, hne_r, hne_r1, hfacr]
      ring
    · simp only [hj0, hj1, ↓reduceIte]
      unfold sweepMid
      have hnot0 : ¬ (j ≤ 0) := by omega
      simp [hnot0, hj1]

/-- Inner induction for `sweepDown α p (sweepMid α r p) = exactDiamond α (r + 1)`. -/
private lemma sweepDown_mid_eq {α : ℚ} (hα : 0 < α) {r : ℕ} (hr : 1 ≤ r) :
    ∀ p, p < r → sweepDown α p (sweepMid α r p) = exactDiamond α (r + 1)
  | 0, _ => by
      simpa [sweepDown] using applyGate_step_zero hα hr
  | p + 1, hp => by
      have hstep : applyGate (α * (p + 2 : ℚ)) (p + 1) (sweepMid α r (p + 1)) = sweepMid α r p := by
        have h := applyGate_step_inner hα (r := r) (p := p + 1) (by omega) hp
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
      simpa [sweepDown, hstep] using sweepDown_mid_eq hα hr p (by omega)

/-- **Unified Integrable α-Diamond Theorem**:
    For every `α > 0` and every `r ∈ ℕ`, `diamondState α r = exactDiamond α r`. -/
theorem diamondState_eq_exact {α : ℚ} (hα : 0 < α) :
    ∀ r : ℕ, diamondState α r = exactDiamond α r
  | 0 => by
      funext j
      unfold diamondState exactDiamond
      by_cases hj : j = 0
      · rw [hj]; simp [alphaProd_empty]
      · simp [hj]
  | 1 => by
      funext j
      unfold diamondState sweepDown applyGate exactDiamond
      have h0 : diamondState α 0 = fun i => if i = 0 then 1 else 0 := rfl
      rw [h0]
      by_cases hj0 : j = 0
      · rw [hj0]; simp [alphaProd]
      · by_cases hj1 : j = 1
        · rw [hj1]; simp [alphaProd]
        · have hnot : ¬ (j < 1) := by omega
          simp [hj0, hj1, hnot]
  | r + 2 => by
      have ih := diamondState_eq_exact hα (r + 1)
      unfold diamondState
      rw [ih]
      unfold sweepDown
      have houter : applyGate (α * (r + 2 : ℚ)) (r + 1) (exactDiamond α (r + 1)) =
          sweepMid α (r + 1) r := by
        have h := applyGate_outermost hα (r + 1) (by omega)
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
      rw [houter]
      exact sweepDown_mid_eq hα (r := r + 1) (by omega) r (by omega)

/-- **Exact Return-Probability Formula** for all `α > 0` and all `r ∈ ℕ`:
    `diamondState α r 0 = 1 / (α * r + 1)`. -/
theorem diamondState_return_prob {α : ℚ} (hα : 0 < α) (r : ℕ) :
    diamondState α r 0 = 1 / (α * (r : ℚ) + 1) := by
  rw [diamondState_eq_exact hα r]
  unfold exactDiamond
  cases r with
  | zero =>
      simp [alphaProd_empty]
  | succ r =>
      have hpos : 0 < r + 1 := Nat.succ_pos r
      have hfac : (Nat.factorial (r + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hprod : alphaProd α (r + 1) (r + 1) = α * ((r + 1 : ℕ) : ℚ) + 1 := by
        unfold alphaProd; simp
      simp [hpos, hprod, div_self hfac]

/-- Corollary (`α = 1`): Reck causal triangle return probability is `1 / (r + 1)`. -/
theorem reck_diamond_return (r : ℕ) :
    diamondState 1 r 0 = 1 / ((r : ℚ) + 1) := by
  simpa using diamondState_return_prob (α := 1) (by norm_num) r

/-- Corollary (`α = 2`): Clements boundary causal diamond return probability is `1 / (2r + 1)`. -/
theorem clements_diamond_return (r : ℕ) :
    diamondState 2 r 0 = 1 / (2 * (r : ℚ) + 1) := by
  simpa using diamondState_return_prob (α := 2) (by norm_num) r

end PhotonicMesh
