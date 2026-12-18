import PhotonicMesh.BarCost
import PhotonicMesh.ThermalMass

/-! Constants for a simultaneous width and budget comparison. -/
namespace PhotonicMesh.Scale
open Real PhotonicMesh.Predict
noncomputable section
variable {n k r d : ℕ} {ρ C : ℝ}

def rim (n k : ℕ) := (n:ℝ)*(1+log ((n:ℝ)/k))
def body (n k r : ℕ) (ρ : ℝ) := (n:ℝ)*(r:ℝ)^2*ρ*(1+log k)
def J (n k r : ℕ) (ρ : ℝ) := rim n k + body n k r ρ

lemma dimensions (hk : 1 ≤ k) (hn : 4096*k ≤ n) (hr : r = n/(4096*k)) :
    1 ≤ r ∧ 4096*r*k ≤ n ∧ n ≤ 8192*r*k ∧ n/k+1 ≤ 8192*r := by
  have hp : 0 < 4096*k := by omega
  have ha : 1 ≤ r := by rw [hr,Nat.le_div_iff_mul_le hp];omega
  have hb : 4096*r*k ≤ n := by rw [mul_right_comm,hr]; nlinarith [Nat.div_mul_le_self n (4096*k)]
  have hc : n < (r+1)*(4096*k) := (Nat.div_lt_iff_lt_mul hp).mp (by omega : n/(4096*k) < r+1)
  have he : n < 8192*r*k := by nlinarith [Nat.mul_le_mul_right k ha]
  refine ⟨ha,hb,he.le,?_⟩
  exact (Nat.div_lt_iff_lt_mul hk).mpr he

lemma logs (hk : 1 ≤ k) (hn : k ≤ n) (hd : d=n/k+1) :
    log ((d:ℝ)+1) ≤ 3*(1+log ((n:ℝ)/k)) ∧
    8+16*A n d ≤ 40*(1+log k) := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hn' : 1 ≤ (n:ℝ)/k := (one_le_div hp).mpr (by exact_mod_cast hn)
  have hu : (d:ℝ)+1 ≤ 3*((n:ℝ)/k) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact_mod_cast (by rw [hd];nlinarith [Nat.div_mul_le_self n k] : (d+1)*k ≤ 3*n)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by rw [hd];exact Nat.succ_pos _ : 0 < d)
  have hl : ((n:ℝ)+d)/d ≤ 2*k := by
    rw [div_le_iff₀ hd']
    have hs : n < d*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    exact_mod_cast (by nlinarith [Nat.le_mul_of_pos_left d hk] : n+d ≤ 2*k*d)
  have hl1 := log_le_log (by positivity) hu
  have hl2 := log_le_log (by positivity) hl
  rw [log_mul (by norm_num) (by linarith)] at hl1
  rw [log_mul (by norm_num) hp.ne'] at hl2
  unfold A
  constructor
  · linarith [log_nonneg hn',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  · linarith [log_nonneg h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma harmonic_factor (hk : 1 ≤ k) :
    1+log k ≤ 3*(harmonic k:ℝ) := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 := log_le_log (by linarith : 0 < (k:ℝ)) (by linarith : (k:ℝ) ≤ k+1)
  have h3 := log_add_one_le_harmonic k
  push_cast at h3
  have h4 := log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1)⁻¹)
  rw [log_inv] at h4
  have h5 : ((k:ℝ)+1)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma largeEnough (hk : 1 ≤ k) (hn : k ≤ n) (hp : 0 ≤ ρ) :
    0 ≤ rim n k ∧ 0 ≤ body n k r ρ := by
  have hl := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have hh := log_nonneg ((one_le_div (by positivity : 0 < (k:ℝ))).mpr
    (show (k:ℝ) ≤ n by exact_mod_cast hn))
  unfold rim body
  constructor <;> positivity

lemma upper (hk : 1 ≤ k) (hn : 4096*k ≤ n) (hr : r=n/(4096*k)) (hd : d=n/k+1)
    (hp : 0 ≤ ρ) (hc : 0 ≤ C) :
    2*(6*n*log ((d:ℝ)+1) + 6*(C*ρ)*(d:ℝ)^2*n*(8+16*A n d)) ≤
      (36+480*8192^2*C)*J n k r ρ := by
  obtain ⟨hl,hu⟩ := logs hk (by omega : k ≤ n) hd
  obtain ⟨hrim,hbody⟩ := largeEnough (r:=r) hk (by omega : k ≤ n) hp
  have hh : (d:ℝ) ≤ 8192*r := by exact_mod_cast (by rw [hd];exact (dimensions hk hn hr).2.2.2 : d ≤ 8192*r)
  have hk' : 0 ≤ 1 + log k := by linarith [log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)]
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ C*ρ*(d:ℝ)^2*n by positivity)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (show 0 ≤ C*ρ*n*(1+log k) by positivity)
  have he := mul_nonneg hc hrim
  unfold J rim body at *
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

lemma thermal_dominates {b : ℝ} (hk : 1 ≤ k) (hn : 4096*k ≤ n) (hr : r=n/(4096*k))
    (hb : 0 < b) (hm : 0 < Heat.mass (b/n)) :
    rim n k ≤ (b⁻¹+2)*8192^2*body n k r (Heat.mass (b/n))⁻¹ := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hkp : 0 < (k:ℝ) := by linarith
  let u : ℝ := (n:ℝ)/k
  have hu : 1 ≤ u := (one_le_div hkp).mpr (by exact_mod_cast (by omega : k ≤ n))
  have hv : u ≤ 8192*r := (div_le_iff₀ hkp).mpr (by exact_mod_cast (dimensions hk hn hr).2.2.1)
  have ht : log n = log u + log k := by
    unfold u;rw [log_div (by linarith) hkp.ne'];ring
  have hh : 1+log u ≤ u := by linarith [log_le_sub_one_of_pos (by linarith : 0 < u)]
  have hlog := log_nonneg hk'
  have ha : Heat.mass (b/n) ≤ (b⁻¹+2)*u*(1+log k) := by
    have hh' := (Heat.normalization hb hn').2
    have h1 := exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)
    nlinarith [show 0 < b⁻¹ by positivity,mul_le_mul_of_nonneg_left hu (inv_pos.mpr hb).le,
      mul_le_mul_of_nonneg_right hu hlog,mul_nonneg (show 0 ≤ b⁻¹*u by
        have : 0 < u := by linarith
        positivity) hlog]
  have hc := mul_le_mul hh ha hm.le (by linarith : 0 ≤ u)
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ u) hv 2)
    (show 0 ≤ (b⁻¹+2)*(1+log k) by positivity)
  unfold rim body
  change (n:ℝ)*(1+log u) ≤ _
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) n)]

end
end PhotonicMesh.Scale
