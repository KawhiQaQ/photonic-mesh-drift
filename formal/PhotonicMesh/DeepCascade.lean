import Mathlib
import PhotonicMesh.ClementsExact
import PhotonicMesh.HaarTransport

/-! Port projection and finite layer-pair sums. The independent Haar gap is treated
in HaarTransport. The harmonic specialization uses the single-layer Markov recurrence. -/

namespace PhotonicMesh

/-- **Exact Haar Orthogonality of Centered Input & Output Port Screens**:
    Across a Haar-averaged mesh (`J_{i,j} = 1/N`), any two centered port profiles `a, b`
    (`∑ a = 0` or `∑ b = 0`) have zero inner product `∑_{i,j} a_i (1/N) b_j = 0`. -/
theorem port_screen_haar_orthogonality {N : ℕ} (a b : Fin N → ℚ)
    (ha : ∑ i : Fin N, a i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, a i * (1 / (N : ℚ)) * b j = 0 := by
  have hfac :
      ∑ i : Fin N, ∑ j : Fin N, a i * (1 / (N : ℚ)) * b j =
        (∑ i : Fin N, a i) * ((1 / (N : ℚ)) * ∑ j : Fin N, b j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, ha, zero_mul]

/-- **Exact Decoupled Optimality of Weight-Independent Port Screens**:
    Because centered input and output screens are Haar-orthogonal, the residual error
    decomposes into independent squares minimized uniquely at `a = -p_in`, `b = -p_out`. -/
theorem port_screen_quadratic_min {N : ℕ} (E1 : ℚ) (p_in p_out a b : Fin N → ℚ) :
    E1 + (∑ j : Fin N, (a j ^ 2 + 2 * a j * p_in j))
       + (∑ j : Fin N, (b j ^ 2 + 2 * b j * p_out j)) =
      (E1 - (∑ j : Fin N, p_in j ^ 2) - (∑ j : Fin N, p_out j ^ 2))
      + (∑ j : Fin N, (a j + p_in j) ^ 2)
      + (∑ j : Fin N, (b j + p_out j) ^ 2) := by
  have h1 : ∑ j : Fin N, (a j + p_in j) ^ 2 =
      (∑ j : Fin N, (a j ^ 2 + 2 * a j * p_in j)) + ∑ j : Fin N, p_in j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ j : Fin N, (b j + p_out j) ^ 2 =
      (∑ j : Fin N, (b j ^ 2 + 2 * b j * p_out j)) + ∑ j : Fin N, p_out j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  linarith

/-- Non-negativity of the quadratic gap confirms global optimality at `a = -p_in, b = -p_out`. -/
theorem port_screen_lower_bound {N : ℕ} (E1 : ℚ) (p_in p_out a b : Fin N → ℚ) :
    E1 - (∑ j : Fin N, p_in j ^ 2) - (∑ j : Fin N, p_out j ^ 2) ≤
      E1 + (∑ j : Fin N, (a j ^ 2 + 2 * a j * p_in j))
         + (∑ j : Fin N, (b j ^ 2 + 2 * b j * p_out j)) := by
  rw [port_screen_quadratic_min]
  have h1 : (0 : ℚ) ≤ ∑ j : Fin N, (a j + p_in j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : (0 : ℚ) ≤ ∑ j : Fin N, (b j + p_out j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Pairwise layer-coupling entry for an `L`-layer independent Haar cascade `U_L ⋯ U₁`
    under shared thermal drift:
    - diagonal `ℓ = ℓ'`: single-layer error `E₁`
    - adjacent `|ℓ - ℓ'| = 1`: deterministic port overlap `C_adj = ⟨p_out°, p_in°⟩`
    - non-adjacent `|ℓ - ℓ'| ≥ 2`: `0` (intervening Haar layer annihilates traceless operators!). -/
def deepLayerCoupling {R : Type*} [Zero R] (E1 C_adj : R) (ℓ ℓ' : ℕ) : R :=
  if ℓ = ℓ' then E1
  else if ℓ + 1 = ℓ' ∨ ℓ' + 1 = ℓ then C_adj
  else 0

/-- **Exact Deep L-Layer Cascade Coupling Formula**:
    For every cascade depth `L ≥ 1`:
    `∑_{ℓ < L} ∑_{ℓ' < L} deepLayerCoupling E₁ C_adj ℓ ℓ' = L * E₁ + 2 * (L - 1) * C_adj`. -/
theorem deep_cascade_exact_formula {R : Type*} [CommRing R] (E1 C_adj : R) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ ℓ ∈ Finset.range L, ∑ ℓ' ∈ Finset.range L, deepLayerCoupling E1 C_adj ℓ ℓ' =
        (L : R) * E1 + 2 * ((L : R) - 1) * C_adj
  | 0, h => by omega
  | 1, _ => by
      simp [deepLayerCoupling]
  | k + 2, _ => by
      have ih := deep_cascade_exact_formula E1 C_adj (k + 1) (by omega)
      have hdouble :
          ∑ ℓ ∈ Finset.range (k + 2), ∑ ℓ' ∈ Finset.range (k + 2), deepLayerCoupling E1 C_adj ℓ ℓ' =
            (∑ ℓ ∈ Finset.range (k + 1), ∑ ℓ' ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj ℓ ℓ')
            + (∑ ℓ ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj ℓ (k + 1))
            + (∑ ℓ' ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj (k + 1) ℓ')
            + deepLayerCoupling E1 C_adj (k + 1) (k + 1) := by
        rw [Finset.sum_range_succ (fun ℓ => ∑ ℓ' ∈ Finset.range (k + 2), deepLayerCoupling E1 C_adj ℓ ℓ') (k + 1)]
        have hrow :
            ∑ ℓ ∈ Finset.range (k + 1), ∑ ℓ' ∈ Finset.range (k + 2), deepLayerCoupling E1 C_adj ℓ ℓ' =
              (∑ ℓ ∈ Finset.range (k + 1), ∑ ℓ' ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj ℓ ℓ')
              + ∑ ℓ ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj ℓ (k + 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [Finset.sum_range_succ]
        rw [hrow, Finset.sum_range_succ (fun ℓ' => deepLayerCoupling E1 C_adj (k + 1) ℓ') (k + 1)]
        ring
      have hcol : ∑ ℓ ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj ℓ (k + 1) = C_adj := by
        rw [Finset.sum_eq_single k]
        · unfold deepLayerCoupling
          have hne : k ≠ k + 1 := by omega
          rw [if_neg hne, if_pos (Or.inl rfl)]
        · intro ℓ hℓ hne
          have hlt : ℓ < k + 1 := Finset.mem_range.mp hℓ
          unfold deepLayerCoupling
          have h1 : ℓ ≠ k + 1 := by omega
          have h2 : ¬ (ℓ + 1 = k + 1 ∨ k + 1 + 1 = ℓ) := by omega
          rw [if_neg h1, if_neg h2]
        · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) habs
      have hrow : ∑ ℓ' ∈ Finset.range (k + 1), deepLayerCoupling E1 C_adj (k + 1) ℓ' = C_adj := by
        rw [Finset.sum_eq_single k]
        · unfold deepLayerCoupling
          have hne : k + 1 ≠ k := by omega
          rw [if_neg hne, if_pos (Or.inr rfl)]
        · intro ℓ' hℓ' hne
          have hlt : ℓ' < k + 1 := Finset.mem_range.mp hℓ'
          unfold deepLayerCoupling
          have h1 : k + 1 ≠ ℓ' := by omega
          have h2 : ¬ (k + 1 + 1 = ℓ' ∨ ℓ' + 1 = k + 1) := by omega
          rw [if_neg h1, if_neg h2]
        · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) habs
      have hdiag : deepLayerCoupling E1 C_adj (k + 1) (k + 1) = E1 := by
        simp [deepLayerCoupling]
      rw [hdouble, ih, hcol, hrow, hdiag]
      push_cast
      ring

/-- **Exact Inter-Layer Coupling Annihilation**:
    When optimal harmonic port screens zero out `p_in° = p_out° = 0` (`C_adj = 0`),
    inter-layer coupling vanishes identically and `E_deep(L) = L · E_port`! -/
theorem deep_cascade_screen_annihilation {R : Type*} [CommRing R] (E_port : R) {L : ℕ} (hL : 1 ≤ L) :
    ∑ ℓ ∈ Finset.range L, ∑ ℓ' ∈ Finset.range L, deepLayerCoupling E_port 0 ℓ ℓ' =
      (L : R) * E_port := by
  rw [deep_cascade_exact_formula E_port 0 L hL]
  ring

/-- **Exact Closed-Form Deep L-Layer Reck Formula**:
    For uncalibrated Reck under shared uniform common-mode drift, inter-layer harmonic
    coupling doubles the leading cubic slope from `L N³/24` to `(2L - 1) N³/24`! -/
theorem reck_deep_exact_formula {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    let E1 := reckEpi N
    let V := ∑ j ∈ Finset.range N, (reckHarmProfile N j - ((N : ℚ) - 1) / 2) ^ 2
    ∑ ℓ ∈ Finset.range L, ∑ ℓ' ∈ Finset.range L, deepLayerCoupling E1 V ℓ ℓ' =
      (2 * (L : ℚ) - 1) * ((N : ℚ) ^ 3 / 24 - (N : ℚ) ^ 2 / 4)
      - (2 * (L : ℚ) + 17) * (N : ℚ) / 24
      + ((L : ℚ) * (N : ℚ) + 1) / 2 * harm N := by
  intro E1 V
  rw [deep_cascade_exact_formula E1 V L hL]
  dsimp only [E1, V]
  rw [reck_Epi_closed_form hN, reck_port_var_closed_form hN]
  ring

/-- Centered endpoint overlap of an even Clements mesh, propagated exactly in ℚ.
An active pair receives half the common-mode generator on each of its ports.
The equal pair increment commutes with its doubly stochastic gate. -/
def clementsAdjacentOverlap (m : ℕ) : ℚ := Id.run do
  let n := 2 * m
  let gates := (List.range n).flatMap fun c =>
    ((List.range (n - 1)).filter fun p => (p + c) % 2 == 1).map fun p => (p, clementsK n p c)
  let step := fun (v : Array ℚ) (gate : ℕ × ℕ) =>
    let (p, k) := gate
    let x := v[p]!
    let y := v[p + 1]!
    let w : ℚ := k
    let a := (x + w * y) / (1 + w) + 1 / 2
    let b := (w * x + y) / (1 + w) + 1 / 2
    (v.setIfInBounds p a).setIfInBounds (p + 1) b
  let initial := Array.replicate n (0 : ℚ)
  let left := gates.foldl step initial
  let right := gates.reverse.foldl step initial
  let center : ℚ := (gates.length : ℚ) / n
  return ((List.range n).map fun j => (left[j]! - center) * (right[j]! - center)).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
/-- The neighbor term for the twelve-mode Clements experiment. -/
theorem clements_adjacent_twelve : clementsAdjacentOverlap 6 = 394 / 1925 := by decide +kernel

end PhotonicMesh
