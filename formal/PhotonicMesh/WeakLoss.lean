import Mathlib

/-! Coordinate form of the normalized fidelity and phase-insensitive
Frobenius curvature. No power series remainder is assumed. -/
open Filter Topology Complex Finset
noncomputable section
namespace PhotonicMesh.Loss
variable {ι : Type*} [Fintype ι]
def power (u : ι → ℂ) := ∑ i, normSq (u i)
def ov (u v : ι → ℂ) := ∑ i, star (u i) * v i
def curvature (u d : ι → ℂ) := power d - normSq (ov u d) / power u
def fidelity (u v : ι → ℂ) := normSq (ov u v) / (power u * power v)
def dist2 (u v : ι → ℂ) := power u + power v - 2 * ‖ov u v‖

lemma ov_self (u : ι → ℂ) : ov u u = power u := by
  simp only [ov,power,Complex.ofReal_sum]
  exact sum_congr rfl (fun i _ => by rw [mul_comm,← starRingEnd_apply,Complex.mul_conj])

lemma ov_shift (u d : ι → ℂ) (t : ℝ) :
    ov u (fun i => u i + t*d i) = power u + t*ov u d := by
  rw [← ov_self]
  simp only [ov,mul_add,sum_add_distrib,mul_sum]
  exact congrArg _ (sum_congr rfl (fun i _ => by ring))

lemma power_shift (u d : ι → ℂ) (t : ℝ) :
    power (fun i => u i + t*d i) =
      power u + t^2*power d + 2*t*(ov u d).re := by
  simp only [power,ov,Complex.re_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  simp [Complex.normSq_apply,← starRingEnd_apply]
  ring

theorem determinant (u d : ι → ℂ) (t : ℝ) :
    power u * power (fun i => u i + t*d i) - normSq (ov u (fun i => u i + t*d i)) =
      t^2 * (power u * power d - normSq (ov u d)) := by
  rw [power_shift,ov_shift]
  simp [Complex.normSq_apply]
  ring

lemma cont_power : Continuous (power (ι:=ι)) :=
  continuous_finsetSum _ (fun i _ => continuous_normSq.comp (continuous_apply i))

lemma cont_ov (u : ι → ℂ) : Continuous (ov u) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

variable (v : ℝ → ι → ℂ) (d : ι → ℂ)
    (hd : ∀ i, HasDerivAt (fun t => v t i) (d i) 0)
    (hu : 0 < power (v 0))
include hd hu in
theorem weak_loss :
    Tendsto (fun t => power (v 0) * (1 - fidelity (v 0) (v t)) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (curvature (v 0) d)) := by
  let u := v 0
  let z (t : ℝ) := fun i => slope (fun t => v t i) 0 t
  have hs : Tendsto z (𝓝[≠] (0:ℝ)) (𝓝 d) := tendsto_pi_nhds.mpr
    (fun i => (hd i).tendsto_slope)
  have hv : Tendsto v (𝓝[≠] (0:ℝ)) (𝓝 u) := tendsto_pi_nhds.mpr (fun i =>
    (hd i).continuousAt.continuousWithinAt)
  have hp := cont_power.continuousAt.tendsto.comp hv
  have hnum := ((cont_power.continuousAt.tendsto.comp hs).const_mul (power u)).sub
    (continuous_normSq.continuousAt.tendsto.comp ((cont_ov u).continuousAt.tendsto.comp hs))
  have h := hnum.div hp hu.ne'
  have ht : (power u * power d - normSq (ov u d)) / power u = curvature u d := by
    unfold curvature; have hn : power u ≠ 0 := hu.ne'; field_simp
  rw [ht] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hp.eventually_ne hu.ne'] with t ht hp'
  have hn : t ≠ 0 := ht
  have eq : (fun i => u i + t*z t i) = v t := by
    funext i
    have ha : (t:ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [u,z,slope_def_module,sub_zero,Complex.real_smul,Complex.ofReal_inv]
    field_simp; ring
  have e := determinant u (z t) t
  rw [eq] at e
  change (power u * power (z t) - normSq (ov u (z t))) / power (v t) =
    power u * (1 - fidelity u (v t)) / t^2
  have h₀ : power u ≠ 0 := hu.ne'
  change power (v t) ≠ 0 at hp'
  unfold fidelity
  field_simp
  linear_combination -e

include hd hu in
theorem weak_phase (h : ∀ t, power (v t) = power (v 0)) :
    Tendsto (fun t => dist2 (v 0) (v t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (curvature (v 0) d)) := by
  have hv : Tendsto v (𝓝[≠] (0:ℝ)) (𝓝 (v 0)) := tendsto_pi_nhds.mpr (fun i =>
    (hd i).continuousAt.continuousWithinAt)
  have hn := ((cont_ov (v 0)).continuousAt.tendsto.comp hv).norm
  rw [ov_self,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at hn
  have hl := (tendsto_const_nhds (x:=2*power (v 0))).div
    (hn.const_add (power (v 0))) (by positivity)
  have he : 2 * power (v 0) / (power (v 0) + power (v 0)) = 1 := by
    rw [two_mul,div_self (by positivity)]
  rw [he] at hl
  have hh := (weak_loss v d hd hu).mul hl
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  change _ * (2 * power (v 0) / (power (v 0) + ‖ov (v 0) (v t)‖)) = _
  unfold dist2 fidelity
  rw [h t,Complex.normSq_eq_norm_sq]
  have hp : 0 < power (v 0) + ‖ov (v 0) (v t)‖ := by positivity
  field_simp
  ring
end PhotonicMesh.Loss
