import PhotonicMesh.RayDecoder
import PhotonicMesh.DenseUpper
import PhotonicMesh.ScaleFactors

/-! From normalized local distances to the lag envelope. -/
namespace PhotonicMesh.Predict
open Real Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h d r n : ℕ} {N a L U D : ℝ}

/-- The filled samples agree to within 6d pitches. The two powers are
one for the exponential covariance and two for the Gaussian covariance. -/
theorem near_power {v w : Fin h → E} (p : ℕ) (ha : 0 < a) (hn : 0 < N)
    (δ : Fin h → ℝ) (pos : ∀ i, 0 ≤ δ i) (dist : ∀ i, δ i ≤ 6*d)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i, ‖w i‖ = 1)
    (cov : ∀ i, inner ℝ (v i) (w i) = exp (-(a*(δ i/N)^p))) :
    envelope (fun i => v i-w i) (2*a*(6*(d:ℝ)/N)^p) := by
  refine smooth (by positivity) fun i => (regular (h1 i) (h2 i) (cov i)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (pos _) hn.le)
    (div_le_div_of_nonneg_right (dist _) hn.le) _) (by positivity)

lemma radial_ratio (hl : 0 < L) (hu : L ≤ U) (hn : 0 < N)
    {i j : Fin h} {x y : ℝ}
    (hx : L*((Nat.dist i.val j.val:ℝ)+1) ≤ N*x) (hy : N*y ≤ U*h) (hp : 0 < y) :
    log (y/x) ≤ log (U/L) + log h - log ((Nat.dist i.val j.val:ℝ)+1) := by
  have hx' : 0 < x := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hx) hn.le
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by have := i.isLt;omega)
  have hu' := hl.trans_le hu
  rw [← log_mul (by positivity) hh.ne',← log_div (by positivity) (by positivity)]
  refine log_le_log (by positivity) ?_
  rw [div_mul_eq_mul_div,div_div,div_le_div_iff₀ hx' (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  nlinarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ L*((Nat.dist i.val j.val:ℝ)+1)
    by positivity),mul_le_mul_of_nonneg_left hx (show 0 ≤ U*h by positivity)]

theorem radial_heat {v w : Fin h → E} (hl : 0 < L) (hu : L ≤ U)
    (hn : 0 < N) (hd : 0 < D)
    (R : Bool → Bool → Fin h → Fin h → ℝ)
    (lo : ∀ a b i j, L*((Nat.dist i.val j.val:ℝ)+1) ≤ N*R a b i j)
    (hi : ∀ a b i j, N*R a b i j ≤ U*h)
    (cov : ∀ a b i j, inner ℝ (if a then v i else w i) (if b then v j else w j) =
      Heat.mass (R a b i j)/D) :
    envelope (fun i => v i-w i) (2*(4+log (U/L))/D) := by
  have hr (a b i j) : 0 < R a b i j := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (lo a b i j)) hn.le
  exact heat (log_nonneg ((one_le_div hl).mpr hu)) hd R hr
    (fun a b c d i j => radial_ratio hl hu hn (lo c d i j) (hi a b i j) (hr a b i j)) cov

lemma envelope_mono {G : Fin h → E} {x y : ℝ} (hh : envelope G x) (hxy : x ≤ y) :
    envelope G y := fun i j => (hh i j).trans
      (mul_le_mul_of_nonneg_right hxy (by linarith [lag_one h (Nat.dist i.val j.val)]))

theorem power_scale {v w : Fin h → E} (p : ℕ) (ha : 0 < a) (hn : 0 < N)
    (hd : d ≤ 8192*r) (δ : Fin h → ℝ) (pos : ∀ i, 0 ≤ δ i) (dist : ∀ i, δ i ≤ 6*d)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i, ‖w i‖ = 1)
    (cov : ∀ i, inner ℝ (v i) (w i) = exp (-(a*(δ i/N)^p))) :
    envelope (fun i => v i-w i) ((2*a*49152^p)*((r:ℝ)/N)^p) := by
  refine envelope_mono (near_power p ha hn δ pos dist h1 h2 cov) ?_
  rw [mul_assoc (2*a),← mul_pow,← mul_div_assoc]
  have he : (d:ℝ) ≤ 8192*r := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hn.le) _) (by positivity)

/-- For d bounded, D ≤ C/log n suffices to absorb the harmonic sum. -/
lemma bounded_cost {C : ℝ} (hn : 4 ≤ n) (hd : 0 < d) (hs : d ≤ n)
    (hp : 0 ≤ D) (hc : D * log n ≤ C) : D*(8+16*A n d) ≤ 96*C := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hu : ((n:ℝ)+d)/d ≤ 2*n := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<d)]
    have hh : (d:ℝ) ≤ n := by exact_mod_cast hs
    nlinarith
  have he := log_le_log (by positivity) hu
  rw [log_mul (by norm_num) hn0.ne'] at he
  have hlog : (1:ℝ)/2 ≤ log n := by
    have hb := log_le_sub_one_of_pos (inv_pos.mpr hn0)
    rw [log_inv] at hb
    have hh : (n:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  unfold A
  have hle : 8+16*(1+log (((n:ℝ)+d)/d)) ≤ 96*log n := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hle hp]

lemma dense_cost {m : ℕ} {C : ℝ} (hm : 2 ≤ m)
    (hp : 0 ≤ D) (hc : D * log (↑(2*m:ℕ):ℝ) ≤ C) :
    cap m D ≤ 6*log 5 + 96*864*C := by
  have ht := bounded_cost (by omega : 4 ≤ 2*m) (by decide : 0 < 4) (by omega) hp hc
  have h1 := mul_nonneg hp (A_pos (n:=2*m) (by decide : 0 < 4))
  unfold cap
  linarith

end
end PhotonicMesh.Predict
