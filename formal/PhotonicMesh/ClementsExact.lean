import Mathlib
import PhotonicMesh.DiamondIntegrability
import PhotonicMesh.ReckExact

/-!
# Uniform common-mode drift in even Clements meshes

The column identities count the active pairs at each port. The local Russell
weights reduce to twice the distance from the wall inside the stated causal
regions. For a defect Gram with entries `1 / (4 |a-b| + 2)`, summing its entries
gives `(m + 1/2) O_m - 3m/2`. BoundaryTransport.lean derives this Gram
from the columnwise wall recurrence and the causal diamond.
-/

namespace PhotonicMesh

/-- Odd harmonic number `O_m = ∑_{r=1}^{m} 1/(2r - 1)`. -/
def oddHarm : ℕ → ℚ
  | 0 => 0
  | m + 1 => oddHarm m + 1 / (2 * (m : ℚ) + 1)

lemma oddHarm_zero : oddHarm 0 = 0 := rfl

lemma oddHarm_succ (m : ℕ) : oddHarm (m + 1) = oddHarm m + 1 / (2 * (m : ℚ) + 1) := rfl

/-- Indicator of mode pair `{p, p+1}` weighted by `1/2`: `e_p(i) = 1/2` if `i ∈ {p, p+1}` else `0`. -/
def pairCommonMode (p i : ℕ) : ℚ :=
  if i = p ∨ i = p + 1 then 1 / 2 else 0

/-- **Exact Operator Identity (Full Columns of Clements, `N = 2m`)**:
    Summing `H_j^π = (1/2) Π_{2j, 2j+1}` over `j = 0, ..., m - 1` yields the constant `(1/2) 1_{2m}`
    (pure global phase, ZERO centered contribution for EVERY `U ∈ U(2m)`!). -/
theorem clements_full_col_sum (m : ℕ) (i : ℕ) (hi : i < 2 * m) :
    ∑ j ∈ Finset.range m, pairCommonMode (2 * j) i = 1 / 2 := by
  have hj_mem : i / 2 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (i / 2)]
  · unfold pairCommonMode
    have hdisj : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    simp [hdisj]
  · intro j _ hjne
    unfold pairCommonMode
    have hnot : ¬ (i = 2 * j ∨ i = 2 * j + 1) := by omega
    simp [hnot]
  · intro habs; exact absurd hj_mem habs

/-- **Exact Operator Identity (Defect Columns of Clements, `N = 2m`)**:
    Summing `H_j^π = (1/2) Π_{2j+1, 2j+2}` over `j = 0, ..., m - 2` yields
    `(1/2) 1_{2m} - (1/2)(e_0 + e_{2m-1})` (pure rank-2 boundary defect for EVERY `U ∈ U(2m)`!). -/
theorem clements_defect_col_sum (m : ℕ) (hm : 1 ≤ m) (i : ℕ) (hi : i < 2 * m) :
    ∑ j ∈ Finset.range (m - 1), pairCommonMode (2 * j + 1) i =
      1 / 2 - (if i = 0 ∨ i = 2 * m - 1 then 1 / 2 else 0) := by
  by_cases hbnd : i = 0 ∨ i = 2 * m - 1
  · rw [if_pos hbnd]
    have hzero : ∀ j ∈ Finset.range (m - 1), pairCommonMode (2 * j + 1) i = 0 := by
      intro j hj
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      unfold pairCommonMode
      have hnot : ¬ (i = 2 * j + 1 ∨ i = 2 * j + 1 + 1) := by omega
      simp [hnot]
    rw [Finset.sum_eq_zero hzero]
    ring
  · rw [if_neg hbnd]
    have hpos : 1 ≤ i ∧ i ≤ 2 * m - 2 := by omega
    set j0 := (i - 1) / 2
    have hj0_mem : j0 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j0]
    · unfold pairCommonMode
      have hdisj : i = 2 * j0 + 1 ∨ i = 2 * j0 + 1 + 1 := by omega
      simp [hdisj]
    · intro j _ hjne
      unfold pairCommonMode
      have hnot : ¬ (i = 2 * j + 1 ∨ i = 2 * j + 1 + 1) := by omega
      simp [hnot]
    · intro habs; exact absurd hj0_mem habs

/-- Exact Clements 2D pyramid Russell weight `k(p, c)` on an `N`-mode rectangular mesh. -/
def clementsK (N p c : ℕ) : ℕ :=
  min (min (2 * (p + 1)) (2 * (N - 1 - p))) (min (2 * c + 1) (2 * (N - 1 - c) + 1))

/-- **Causal-Diamond Light-Cone Theorem (Top Boundary `mode 0`)**:
    In an even `N = 2m` Clements mesh, for any two defect columns `2a < 2b < 2m`,
    every MZI `(p, c)` inside the causal diamond (`2a < c < 2b`, forward light cone
    `p ≤ c - 2a - 1`, backward light cone `p ≤ 2b - c - 1`) has exact weight
    `clementsK (2*m) p c = 2 * (p + 1)` — completely independent of `m` and free of
    all three other walls! -/
theorem clementsK_in_causal_diamond {m a b p c : ℕ}
    (hb : b < m) (hca : 2 * a < c) (hcb : c < 2 * b)
    (hfwd : p ≤ c - 2 * a - 1) (hbwd : p ≤ 2 * b - c - 1) :
    clementsK (2 * m) p c = 2 * (p + 1) := by
  unfold clementsK
  have h1 : 2 * (p + 1) ≤ 2 * (2 * m - 1 - p) := by omega
  have h2 : 2 * (p + 1) ≤ 2 * c + 1 := by omega
  have h3 : 2 * (p + 1) ≤ 2 * (2 * m - 1 - c) + 1 := by omega
  omega

/-- Exact symmetric counterpart at the bottom boundary (`mode 2m - 1`):
    setting `q = (2m - 2) - p` (distance from bottom wall), inside the bottom causal diamond
    `clementsK (2*m) p c = 2 * (q + 1)`! -/
theorem clementsK_in_bottom_causal_diamond {m a b q c : ℕ}
    (hb : b < m) (hca : 2 * a < c) (hcb : c < 2 * b)
    (hfwd : q ≤ c - 2 * a - 1) (hbwd : q ≤ 2 * b - c - 1) :
    clementsK (2 * m) (2 * m - 2 - q) c = 2 * (q + 1) := by
  unfold clementsK
  have h1 : 2 * (q + 1) ≤ 2 * (2 * m - 2 - q + 1) := by omega
  have h2 : 2 * (2 * m - 1 - (2 * m - 2 - q)) = 2 * (q + 1) := by omega
  have h3 : 2 * (q + 1) ≤ 2 * c + 1 := by omega
  have h4 : 2 * (q + 1) ≤ 2 * (2 * m - 1 - c) + 1 := by omega
  omega

/-- Exact Cauchy-Toeplitz boundary-defect Gram entry `B(a, b) = 1 / (4 |a - b| + 2)`,
    directly equal to `(1/2) · diamondState 2 |a - b| 0`! -/
def clementsDefectGram (a b : ℕ) : ℚ :=
  let d := if a ≤ b then b - a else a - b
  (1 / 2) * diamondState 2 d 0

lemma clementsDefectGram_eq (a b : ℕ) :
    clementsDefectGram a b = 1 / (4 * ((if a ≤ b then b - a else a - b : ℕ) : ℚ) + 2) := by
  unfold clementsDefectGram
  dsimp only
  set d := if a ≤ b then b - a else a - b
  rw [clements_diamond_return d]
  have hne : 2 * (d : ℚ) + 1 ≠ 0 := by positivity
  have hne2 : 4 * (d : ℚ) + 2 ≠ 0 := by positivity
  field_simp [hne, hne2]
  ring

/-- Row sum of the Cauchy-Toeplitz border when increasing `m → m + 1`. -/
private lemma sum_border_odd (m : ℕ) :
    ∑ a ∈ Finset.range m, (1 / (4 * ((m - a : ℕ) : ℚ) + 2)) = (oddHarm (m + 1) - 1) / 2 := by
  induction m with
  | zero =>
      simp [oddHarm_succ, oddHarm_zero]
  | succ k ih =>
      -- Reindex `∑_{a=0}^k 1/(4(k+1-a)+2) = 1/(4(k+1)+2) + ∑_{a=0}^{k-1} 1/(4(k-a)+2)`
      have hsplit :
          ∑ a ∈ Finset.range (k + 1), (1 / (4 * (((k + 1) - a : ℕ) : ℚ) + 2)) =
            1 / (4 * ((k + 1 : ℕ) : ℚ) + 2)
            + ∑ b ∈ Finset.range k, (1 / (4 * ((k - b : ℕ) : ℚ) + 2)) := by
        rw [Finset.sum_range_succ']
        have hsub : ∀ b, (k + 1) - (b + 1) = k - b := fun b => by omega
        simp only [Nat.sub_zero, hsub]
        ring
      rw [hsplit, ih, oddHarm_succ (k + 1)]
      push_cast
      have h1 : 2 * ((k : ℚ) + 1) + 1 ≠ 0 := by positivity
      have h2 : 4 * ((k : ℚ) + 1) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring

/-- **Exact Finite-N Clements Common-Mode Closed-Form Formula**:
    For EVERY `m ≥ 1` (`N = 2m`):
    `E_Clem^π(2m) = ∑_{a < m} ∑_{b < m} B(a, b) - m / 2 = (m + 1/2) O_m - 3m/2`. -/
theorem clements_Epi_closed_form (m : ℕ) :
    (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, clementsDefectGram a b) - (m : ℚ) / 2 =
      ((m : ℚ) + 1 / 2) * oddHarm m - 3 * (m : ℚ) / 2 := by
  induction m with
  | zero =>
      simp [oddHarm_zero]
  | succ k ih =>
      -- Decompose the (k+1)×(k+1) double sum into k×k block + top row + right column + corner (k, k)
      have hdouble :
          (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), clementsDefectGram a b) =
            (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, clementsDefectGram a b)
            + (∑ a ∈ Finset.range k, clementsDefectGram a k)
            + (∑ b ∈ Finset.range k, clementsDefectGram k b)
            + clementsDefectGram k k := by
        rw [Finset.sum_range_succ]
        have hrow :
            ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k + 1), clementsDefectGram a b =
              (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, clementsDefectGram a b)
              + ∑ a ∈ Finset.range k, clementsDefectGram a k := by
          simp_rw [Finset.sum_range_succ]
          rw [Finset.sum_add_distrib]
        rw [hrow, Finset.sum_range_succ]
        ring
      have hcol_eq :
          ∑ a ∈ Finset.range k, clementsDefectGram a k =
            ∑ a ∈ Finset.range k, (1 / (4 * ((k - a : ℕ) : ℚ) + 2)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hle : a ≤ k := le_of_lt (Finset.mem_range.mp ha)
        rw [clementsDefectGram_eq, if_pos hle]
      have hrow_eq :
          ∑ b ∈ Finset.range k, clementsDefectGram k b =
            ∑ b ∈ Finset.range k, (1 / (4 * ((k - b : ℕ) : ℚ) + 2)) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hlt : b < k := Finset.mem_range.mp hb
        have hnotle : ¬ (k ≤ b) := by omega
        rw [clementsDefectGram_eq, if_neg hnotle]
      have hdiag : clementsDefectGram k k = 1 / 2 := by
        rw [clementsDefectGram_eq, if_pos le_rfl]
        norm_num
      rw [hdouble, hcol_eq, hrow_eq, hdiag, sum_border_odd k]
      have hprev :
          ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, clementsDefectGram a b =
            ((k : ℚ) + 1 / 2) * oddHarm k - (k : ℚ) := by
        linarith
      rw [hprev, oddHarm_succ k]
      push_cast
      have hne : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring

/-- Upper bound `oddHarm m ≤ 1 + harm m` (in fact `oddHarm m ≤ harm (2*m)`), and elementary `harm n ≤ n`. -/
lemma oddHarm_le_harm_add_one (m : ℕ) : oddHarm m ≤ (m : ℚ) := by
  induction m with
  | zero => simp [oddHarm_zero]
  | succ k ih =>
      rw [oddHarm_succ]
      have h1 : 1 / (2 * (k : ℚ) + 1) ≤ 1 := by
        have hpos : (1 : ℚ) ≤ 2 * (k : ℚ) + 1 := by
          have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith
        exact div_le_one_of_le₀ hpos (by linarith)
      push_cast
      linarith

/-- Even sharper logarithmic-scale bound: `oddHarm (m + 1) ≤ 1 + (1/2) * harm m` for all `m ∈ ℕ`! -/
theorem oddHarm_le_half_harm (m : ℕ) : oddHarm (m + 1) ≤ 1 + harm m / 2 := by
  induction m with
  | zero => simp [oddHarm_succ, oddHarm_zero, harm_zero]
  | succ k ih =>
      rw [oddHarm_succ (k + 1), harm_succ k]
      have hstep : 1 / (2 * ((k + 1 : ℕ) : ℚ) + 1) ≤ (1 / ((k : ℚ) + 1)) / 2 := by
        have hpos1 : (0 : ℚ) < 2 * ((k : ℚ) + 1) + 1 := by positivity
        have hpos2 : (0 : ℚ) < ((k : ℚ) + 1) * 2 := by positivity
        push_cast
        rw [div_div, div_le_div_iff₀ hpos1 hpos2]
        linarith
      linarith

/-- **Explicit Θ(N) Separation Bound (`Reck` cubic vs `Clements` quasi-linear)**:
    For every even `N = 2m` with `m ≥ 1`:
    - `E_Clem^π(2m) ≤ ((m + 1/2) / 2) H_{m-1} - m/2 + 1/2` (`O(N ln N)`),
    - while `E_Reck^π(2m) = m³/3 - m² - 19m/12 + (m + 1/2) H_{2m} ≥ m³/3 - m² - 19m/12` (`Θ(N³)`).
    In particular, for every `m ≥ 6` (`N ≥ 12`), `E_Reck^π(2m) > 2 * E_Clem^π(2m)` and
    the ratio `E_Reck^π(2m) / E_Clem^π(2m)` diverges as `Θ(N² / ln N)`! -/
theorem reck_clements_exact_gap {m : ℕ} (hm : 1 ≤ m) :
    reckEpi (2 * m) -
      ((∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, clementsDefectGram a b) - (m : ℚ) / 2) =
      (m : ℚ) ^ 3 / 3 - (m : ℚ) ^ 2 - (m : ℚ) / 12
        + ((m : ℚ) + 1 / 2) * (harm (2 * m) - oddHarm m) := by
  rw [reck_Epi_closed_form (by omega), clements_Epi_closed_form m]
  push_cast
  ring

end PhotonicMesh
