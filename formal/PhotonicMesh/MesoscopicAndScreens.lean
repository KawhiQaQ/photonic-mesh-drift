import Mathlib
import PhotonicMesh.ClementsExact

open Matrix

/-! Finite covariance and screen inequalities. The phase-contrast lemma is
conditional on its two group bounds. Screen minimization is for fixed actuator locations. -/

namespace PhotonicMesh

/-- **PSD Bump-Mixture Lower Bound**:
    For any finite nonnegative mixture of rank-1 modes `v ω` with weights `w ω ≥ 0`
    and any positive semidefinite quadratic form `Q(v) ≥ 0`, restricting the mixture to
    any sub-collection `Ω₀ ⊆ Ω` yields a rigorous lower bound. -/
theorem psd_bump_lower_bound {ι : Type*} [DecidableEq ι] (Ω Ω₀ : Finset ι) (hsub : Ω₀ ⊆ Ω)
    (w : ι → ℝ) (Q : ι → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω) (hQ : ∀ ω ∈ Ω, 0 ≤ Q ω) :
    ∑ ω ∈ Ω₀, w ω * Q ω ≤ ∑ ω ∈ Ω, w ω * Q ω := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro ω hω _
  exact mul_nonneg (hw ω hω) (hQ ω hω)

/-- **Ballistic Half-Chip Contrast Lower Bound**:
    Consider `2m` rays (`N = 2m`) traversing a mesoscopic drift field where at least `m` rays
    accumulate excess phase `≥ +c₀ m` and at least `m` rays accumulate excess phase `≤ -c₀ m`
    (an explicit assumption of this lemma).
    Then the global-phase-invariant (centered) variance across the `2m` modes is at least
    `2 c₀² m³ = (c₀² / 4) N³ = Ω(N³)` — strictly cubic in `N`! -/
theorem mesoscopic_ballistic_cubic_lb {m : ℕ} (hm : 1 ≤ m) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (φ : Fin (2 * m) → ℝ)
    (hpos : ∀ j : Fin (2 * m), j.val < m → c0 * (m : ℝ) ≤ φ j)
    (hneg : ∀ j : Fin (2 * m), m ≤ j.val → φ j ≤ -(c0 * (m : ℝ))) :
    2 * c0 ^ 2 * (m : ℝ) ^ 3 ≤
      ∑ j : Fin (2 * m), (φ j - (∑ i : Fin (2 * m), φ i) / (2 * (m : ℝ))) ^ 2 := by
  -- For ANY scalar μ ∈ ℝ, ∑ (φ_j - μ)² ≥ ∑_{j < m} (φ_j - μ)² + ∑_{j ≥ m} (φ_j - μ)²;
  -- pairing j with j + m gives (φ_j - μ)² + (φ_{j+m} - μ)² ≥ (φ_j - φ_{j+m})² / 2 ≥ 2 c₀² m²!
  set μ : ℝ := (∑ i : Fin (2 * m), φ i) / (2 * (m : ℝ))
  have hpair_ineq : ∀ x y : ℝ, (x - y) ^ 2 / 2 ≤ (x - μ) ^ 2 + (y - μ) ^ 2 := by
    intro x y
    have : 0 ≤ ((x - μ) + (y - μ)) ^ 2 / 2 := by positivity
    linarith
  -- Split ∑_{j : Fin (2*m)} into j < m and j ≥ m via Fin.sum_univ_add!
  have hsplit :
      ∑ j : Fin (2 * m), (φ j - μ) ^ 2 =
        ∑ k : Fin m,
          ((φ ⟨k.val, by omega⟩ - μ) ^ 2 + (φ ⟨k.val + m, by omega⟩ - μ) ^ 2) := by
    have h1 :
        ∑ j : Fin (2 * m), (φ j - μ) ^ 2 =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j.val < m), (φ j - μ) ^ 2)
          + (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => ¬ j.val < m), (φ j - μ) ^ 2) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k _; refine ⟨⟨k.val, by omega⟩, ?_, rfl⟩
        simp [k.isLt]
      · intro j hj; rfl
    · refine Finset.sum_bij (fun j hj => ⟨j.val - m, by
          have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ h
        have h1' : ¬ a₁.val < m := (Finset.mem_filter.mp ha₁).2
        have h2' : ¬ a₂.val < m := (Finset.mem_filter.mp ha₂).2
        have hv : a₁.val - m = a₂.val - m := congrArg Fin.val h
        ext; omega
      · intro k _
        refine ⟨⟨k.val + m, by omega⟩, ?_, ?_⟩
        · simp
        · ext; simp
      · intro j hj
        have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
        have heq : (⟨j.val - m + m, by omega⟩ : Fin (2 * m)) = j := by
          ext; dsimp; omega
        rw [heq]
  rw [hsplit]
  have hterm : ∀ k : Fin m,
      2 * c0 ^ 2 * (m : ℝ) ^ 2 ≤
        (φ ⟨k.val, by omega⟩ - μ) ^ 2 + (φ ⟨k.val + m, by omega⟩ - μ) ^ 2 := by
    intro k
    have hp : c0 * (m : ℝ) ≤ φ ⟨k.val, by omega⟩ := hpos ⟨k.val, by omega⟩ k.isLt
    have hn : φ ⟨k.val + m, by omega⟩ ≤ -(c0 * (m : ℝ)) := hneg ⟨k.val + m, by omega⟩ (by simp)
    have hdiff : 2 * c0 * (m : ℝ) ≤ φ ⟨k.val, by omega⟩ - φ ⟨k.val + m, by omega⟩ := by linarith
    have hnn : 0 ≤ 2 * c0 * (m : ℝ) := by positivity
    have hsq : (2 * c0 * (m : ℝ)) ^ 2 ≤ (φ ⟨k.val, by omega⟩ - φ ⟨k.val + m, by omega⟩) ^ 2 :=
      pow_le_pow_left₀ hnn hdiff 2
    have hp2 := hpair_ineq (φ ⟨k.val, by omega⟩) (φ ⟨k.val + m, by omega⟩)
    linarith
  calc
    2 * c0 ^ 2 * (m : ℝ) ^ 3
        = ∑ _k : Fin m, (2 * c0 ^ 2 * (m : ℝ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ k : Fin m, ((φ ⟨k.val, by omega⟩ - μ) ^ 2 + (φ ⟨k.val + m, by omega⟩ - μ) ^ 2) :=
          Finset.sum_le_sum fun k _ => hterm k

/-- Exact cost above a solution of the fixed-location normal equations. -/
theorem screen_schur_excess {q : ℕ}
    (G : Matrix (Fin q) (Fin q) ℝ) (hGsym : Gᵀ = G)
    (E0 : ℝ) (b α_star α : Fin q → ℝ) (hnormal : G.mulVec α_star = -b) :
    E0 + 2 * dotProduct b α + dotProduct α (G.mulVec α) =
      E0 + dotProduct b α_star + dotProduct (α - α_star) (G.mulVec (α - α_star)) := by
  have hsym_bilin : ∀ u v : Fin q → ℝ, dotProduct u (G.mulVec v) = dotProduct v (G.mulVec u) := by
    intro u v
    calc
      dotProduct u (G.mulVec v)
          = dotProduct (G.vecMul u) v := Matrix.dotProduct_mulVec u G v
      _ = dotProduct (Gᵀ.mulVec u) v := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (G.mulVec u) v := by rw [hGsym]
      _ = dotProduct v (G.mulVec u) := dotProduct_comm _ _
  have hexpand :
      dotProduct (α - α_star) (G.mulVec (α - α_star)) =
        dotProduct α (G.mulVec α) - 2 * dotProduct α (G.mulVec α_star) +
          dotProduct α_star (G.mulVec α_star) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_bilin α_star α]
    ring
  rw [hnormal, dotProduct_neg, dotProduct_neg] at hexpand
  have hcomm : dotProduct α b = dotProduct b α := dotProduct_comm α b
  have hcomm2 : dotProduct α_star b = dotProduct b α_star := dotProduct_comm α_star b
  rw [hcomm, hcomm2] at hexpand
  linarith

/-- With estimated screen response, the excess energy pairs the command error with
the projected response error. The normal systems may be singular. -/
theorem screen_estimation_penalty {q : ℕ}
    (G : Matrix (Fin q) (Fin q) ℝ) (hGsym : Gᵀ = G)
    (E0 : ℝ) (b bhat a ahat : Fin q → ℝ)
    (ha : G.mulVec a = -b) (hh : G.mulVec ahat = -bhat) :
    E0 + 2 * dotProduct b ahat + dotProduct ahat (G.mulVec ahat) =
      E0 + dotProduct b a + dotProduct (ahat - a) (b - bhat) := by
  rw [screen_schur_excess G hGsym E0 b a ahat ha, Matrix.mulVec_sub, hh, ha]
  have he : -bhat - -b = b - bhat := by abel
  rw [he]

/-- Fixed-location optimality allows singular positive semidefinite Gram matrices. -/
theorem screen_schur_optimality {q : ℕ}
    (G : Matrix (Fin q) (Fin q) ℝ) (hGsym : Gᵀ = G)
    (hGpsd : ∀ x : Fin q → ℝ, 0 ≤ dotProduct x (G.mulVec x))
    (E0 : ℝ) (b α_star α : Fin q → ℝ)
    (hnormal : G.mulVec α_star = -b) :
    E0 + dotProduct b α_star ≤
      E0 + 2 * dotProduct b α + dotProduct α (G.mulVec α) := by
  rw [screen_schur_excess G hGsym E0 b α_star α hnormal]
  exact le_add_of_nonneg_right (hGpsd _)

/-- **Universal Rank-q Eckart-Young Spectral Lower Bound**:
    For ANY non-increasing nonnegative spectrum `λ : Fin M → ℝ` (`λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{M-1} ≥ 0`)
    and ANY spectral weights `p : Fin M → ℝ` with `0 ≤ p_i ≤ 1` and `∑ p_i ≤ q`
    (the diagonal of any orthogonal projection of rank `≤ q` in the eigenbasis of `C^{1/2} K_c C^{1/2}`),
    the residual error satisfies:
      `∑_{i ≥ q} λ_i ≤ ∑_i (1 - p_i) λ_i`! -/
theorem rank_q_spectral_lower_bound {M q : ℕ} (hq : q ≤ M)
    (lam p : Fin M → ℝ)
    (hlam_nn : ∀ i : Fin M, 0 ≤ lam i)
    (hlam_anti : ∀ i j : Fin M, i.val ≤ j.val → lam j ≤ lam i)
    (hp_lo : ∀ i : Fin M, 0 ≤ p i)
    (hp_hi : ∀ i : Fin M, p i ≤ 1)
    (hp_sum : ∑ i : Fin M, p i ≤ (q : ℝ)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), lam i ≤
      ∑ i : Fin M, (1 - p i) * lam i := by
  by_cases hqM : q = M
  · -- When q = M, the tail sum is empty (= 0), and every (1 - p_i) λ_i ≥ 0!
    have hempty : Finset.univ.filter (fun i : Fin M => q ≤ i.val) = ∅ := by
      ext i; simp; omega
    rw [hempty, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hp_hi i]) (hlam_nn i)
  · -- When q < M, pivot at t = λ_q!
    have hq_lt : q < M := by omega
    let t : ℝ := lam ⟨q, hq_lt⟩
    -- Notice:
    --   For i < q: (1 - p_i) ≥ 0 and λ_i ≥ t ⇒ (1 - p_i) (λ_i - t) ≥ 0
    --   For i ≥ q: (-p_i) ≤ 0 and λ_i ≤ t ⇒ p_i (t - λ_i) ≥ 0 ⇒ (1 - p_i) λ_i - λ_i = -p_i λ_i ≥ -p_i t!
    have hhead :
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), (1 - p i) * t ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), (1 - p i) * lam i := by
      apply Finset.sum_le_sum
      intro i hi
      have hilt : i.val < q := (Finset.mem_filter.mp hi).2
      have hge : t ≤ lam i := hlam_anti i ⟨q, hq_lt⟩ (le_of_lt hilt)
      exact mul_le_mul_of_nonneg_left hge (by linarith [hp_hi i])
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), (lam i - p i * t) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), (1 - p i) * lam i := by
      apply Finset.sum_le_sum
      intro i hi
      have hige : q ≤ i.val := (Finset.mem_filter.mp hi).2
      have hle : lam i ≤ t := hlam_anti ⟨q, hq_lt⟩ i hige
      have hmul : p i * lam i ≤ p i * t := mul_le_mul_of_nonneg_left hle (hp_lo i)
      linarith
    have hpart :
        ∑ i : Fin M, (1 - p i) * lam i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), (1 - p i) * lam i)
          + (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), (1 - p i) * lam i) := by
      have hcomp :
          Finset.univ.filter (fun i : Fin M => q ≤ i.val) =
            Finset.univ.filter (fun i : Fin M => ¬ i.val < q) := by
        ext i; simp
      rw [hcomp, Finset.sum_filter_add_sum_filter_not]
    have hcard : (Finset.univ.filter (fun i : Fin M => i.val < q)).card = q := by
      have hbij : (Finset.univ.filter (fun i : Fin M => i.val < q)).card = (Finset.range q).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a₁ _ a₂ _ h; ext; exact h
        · intro k hk
          have hkq : k < q := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp [hkq], rfl⟩
      rw [hbij, Finset.card_range]
    have hcomb :
        (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), (1 - p i) * t)
        + (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), (lam i - p i * t)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), lam i)
          + ((q : ℝ) - ∑ i : Fin M, p i) * t := by
      have hp_split :
          ∑ i : Fin M, p i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), p i)
            + (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), p i) := by
        have hcomp :
            Finset.univ.filter (fun i : Fin M => q ≤ i.val) =
              Finset.univ.filter (fun i : Fin M => ¬ i.val < q) := by
          ext i; simp
        rw [hcomp, Finset.sum_filter_add_sum_filter_not]
      have h1 :
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), (1 - p i) * t =
            (q : ℝ) * t - (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q), p i) * t := by
        simp_rw [sub_mul, one_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.sum_mul]
      have h2 :
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), (lam i - p i * t) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), lam i)
            - (∑ i ∈ Finset.univ.filter (fun i : Fin M => q ≤ i.val), p i) * t := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, h2, hp_split]
      ring
    have ht_nn : 0 ≤ t := hlam_nn ⟨q, hq_lt⟩
    have hgap_nn : 0 ≤ ((q : ℝ) - ∑ i : Fin M, p i) * t :=
      mul_nonneg (by linarith) ht_nn
    linarith

/-- Partial physical transfer, in left-to-right matrix product order. -/
def meshPrefix {n} (U : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | t+1 => meshPrefix U t * U t

/-- An optical amplitude can move by at most one waveguide index per column.
This applies to arbitrary complex nearest-neighbor gates. -/
theorem mesh_light_cone {n} (U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (locality : ∀ t (k j : Fin n), k.val + 1 < j.val ∨ j.val + 1 < k.val → U t k j = 0)
    (t : ℕ) (i j : Fin n) (outside : i.val + t < j.val ∨ j.val + t < i.val) :
    meshPrefix U t i j = 0 := by
  induction t generalizing j with
  | zero =>
    have hne : i ≠ j := by intro he; subst j; omega
    simp [meshPrefix, Matrix.one_apply, hne]
  | succ t ih =>
    rw [meshPrefix, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : i.val + t < k.val ∨ k.val + t < i.val
    · rw [ih k h, zero_mul]
    · rw [locality t k j (by omega), mul_zero]

/-- Approximation of a macroscopic test function changes the paired-ray contrast
by at most the uniform approximation error times the total variation of the weights. -/
theorem window_contrast_stability {ι : Type*} [Fintype ι]
    (d f g : ι → ℝ) (η h : ℝ) (hη : ∀ j, |f j - g j| ≤ η)
    (hw : h ≤ ∑ j, d j * g j) :
    h - (∑ j, |d j|) * η ≤ ∑ j, d j * f j := by
  have he (j : ι) : -(|d j| * η) ≤ d j * (f j - g j) := by
    have ha : |d j * (f j - g j)| ≤ |d j| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hη j) (abs_nonneg _)
    exact (abs_le.mp ha).1
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  linarith

/-- The feature vectors of two port responses have scalar contrast at least d
along a kernel-space test h. Centering by any common vector costs at most a factor two. -/
theorem centered_feature_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y center h : E) {d : ℝ} (hd : 0 ≤ d)
    (hgap : d ≤ inner ℝ h (x-y)) :
    d^2 ≤ 2 * ‖h‖^2 * (‖x-center‖^2 + ‖y-center‖^2) := by
  have hab := abs_real_inner_le_norm h (x-y)
  have hc : d ≤ ‖h‖ * ‖x-y‖ :=
    hgap.trans ((le_abs_self _).trans hab)
  have ht : ‖x-y‖ ≤ ‖x-center‖ + ‖y-center‖ := by
    calc ‖x-y‖ = ‖(x-center) - (y-center)‖ := by congr 1; abel
         _ ≤ _ := norm_sub_le _ _
  have hs := pow_le_pow_left₀ hd (hc.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg h))) 2
  have hp : (‖x-center‖ + ‖y-center‖)^2 ≤ 2*(‖x-center‖^2 + ‖y-center‖^2) := by
    nlinarith [sq_nonneg (‖x-center‖ - ‖y-center‖)]
  rw [mul_pow] at hs
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg ‖h‖)])

/-- Summing disjoint pairs supplies the extra factor of width in the cubic lower bound. -/
theorem paired_feature_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (x y : Fin m → E) (center h : E) {d : ℝ} (hd : 0 ≤ d)
    (contrast : ∀ j, d ≤ inner ℝ h (x j - y j)) :
    (m : ℝ) * d^2 ≤ 2 * ‖h‖^2 * ∑ j, (‖x j-center‖^2 + ‖y j-center‖^2) := by
  rw [Finset.mul_sum]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => centered_feature_pair (x j) (y j) center h hd (contrast j)))

/-- Columnwise majorization of an uncentered transport Gram. Physical columns
with fewer gates may be padded with zeros. Subtracting the nonnegative projective
centering correction only reduces this upper bound. -/
theorem column_envelope_upper {C J : Type*} [Fintype C] [Fintype J]
    (g cov : C → J → ℝ) (env : C → ℝ) (mass : ℝ)
    (hg : ∀ c j, 0 ≤ g c j) (hc : ∀ c j, cov c j ≤ env c)
    (he : ∀ c, 0 ≤ env c) (hm : ∀ c, ∑ j, g c j ≤ mass) :
    ∑ c, ∑ j, g c j * cov c j ≤ mass * ∑ c, env c := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  calc ∑ j, g c j * cov c j ≤ ∑ j, g c j * env c :=
         Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc c j) (hg c j))
       _ = (∑ j, g c j) * env c := (Finset.sum_mul _ _ _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right (hm c) (he c)

end PhotonicMesh
