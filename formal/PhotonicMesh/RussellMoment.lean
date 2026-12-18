import PhotonicMesh.MZIAlgebra

/-! Actual continuous sampling integrals, first over the independent phase,
then over the unit uniform variate of the inverse beta sampler. -/
namespace PhotonicMesh.Sample
open Matrix Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 850000

def angle (k u : ℝ) := 2 * Real.arcsin (Real.sqrt (1-u^(1/k)))
def phaseMean (f : ℝ → ℂ) := (∫ t in (0:ℝ)..(2*Real.pi), f t) / (2*Real.pi)
def average (f : ℝ → ℝ → ℂ) := ∫ u in (0:ℝ)..1, phaseMean (f u)

lemma constant (z : ℂ) : phaseMean (fun _ => z) = z := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [phaseMean, intervalIntegral.integral_const, Complex.real_smul]
  push_cast; field_simp; ring

lemma fourier (z : ℂ) (hz : z = I ∨ z = -I) (b : ℂ) :
    phaseMean (fun t => exp (z*t) * b) = 0 := by
  have hn : z ≠ 0 := by rcases hz with rfl|rfl <;> simp
  have he : exp (z * ((2*Real.pi : ℝ) : ℂ)) = 1 := by
    push_cast
    rcases hz with rfl|rfl
    · rw [mul_comm,exp_two_pi_mul_I]
    · rw [neg_mul,exp_neg,mul_comm,exp_two_pi_mul_I,inv_one]
  rw [phaseMean,intervalIntegral.integral_mul_const,integral_exp_mul_complex hn,he]
  simp

lemma dephase (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    phaseMean (fun t => ((phaseDiag t)ᴴ * A * phaseDiag t) i j) = phiDephase A i j := by
  have hc (t : ℝ) : star (exp (I*t)) = exp (-I*t) := by
    rw [← starRingEnd_apply,← Complex.exp_conj];simp
  have eq (t : ℝ) :
      ((phaseDiag t)ᴴ * A * phaseDiag t) =
      !![A 0 0, exp (-I*t)*A 0 1; exp (I*t)*A 1 0, A 1 1] := by
    have ha : exp (-I*t)*A 0 0*exp (I*t) = A 0 0 := by
      rw [mul_right_comm,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]
    have hd : phaseDiag t = diagonal ![exp (I*t),1] := by
      ext r l; fin_cases r <;> fin_cases l <;> simp [phaseDiag]
    rw [hd,diagonal_conjTranspose]
    ext r l
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
    fin_cases r <;> fin_cases l
    · exact (show star (exp (I*t))*A 0 0*exp (I*t) = A 0 0 by rw [hc,ha])
    · change star (exp (I*t))*A 0 1*1 = exp (-I*t)*A 0 1
      rw [hc,mul_one]
    · change star (1:ℂ)*A 1 0*exp (I*t) = exp (I*t)*A 1 0
      rw [star_one,one_mul,mul_comm]
    · change star (1:ℂ)*A 1 1*1 = A 1 1
      rw [star_one,one_mul,mul_one]
  simp_rw [eq,phiDephase_eq_diag]
  fin_cases i <;> fin_cases j
  · exact constant (A 0 0)
  · exact fourier (-I) (Or.inr rfl) (A 0 1)
  · exact fourier I (Or.inl rfl) (A 1 0)
  · exact constant (A 1 1)

lemma angle_sq {k u : ℝ} (hk : 0 < k) (hu : u ∈ Set.uIcc (0:ℝ) 1) :
    Real.sin (angle k u / 2)^2 = 1-u^(1/k) ∧ Real.cos (angle k u / 2)^2 = u^(1/k) := by
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hn : 0 ≤ 1-u^(1/k) := sub_nonneg.mpr (Real.rpow_le_one hu.1 hu.2 (by positivity))
  have hs : Real.sqrt (1-u^(1/k)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact sub_le_self _ (Real.rpow_nonneg hu.1 _)
  have he : Real.sin (angle k u/2)^2 = 1-u^(1/k) := by
    rw [angle,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1-u^(1/k))]) hs,Real.sq_sqrt hn]
  exact ⟨he, by linarith [Real.sin_sq_add_cos_sq (angle k u/2)]⟩

lemma sample_mean {k : ℝ} (hk : 0 < k) (a b : ℂ) :
    (∫ u in (0:ℝ)..1, (↑(Real.sin (angle k u/2)^2) : ℂ)*a+
          (↑(Real.cos (angle k u/2)^2) : ℂ)*b) =
      (a+(k:ℂ)*b)/(k+1) := by
  have he : (∫ u in (0:ℝ)..1, u^(1/k)) = k/(k+1) := by
    rw [integral_rpow (Or.inl (by linarith [show 0 < 1/k by positivity])),
      Real.zero_rpow (by positivity), Real.one_rpow]
    field_simp; ring
  have hc : Continuous (fun u : ℝ => (↑(u^(1/k)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))
  calc
    _ = ∫ u in (0:ℝ)..1, a + (↑(u^(1/k)) : ℂ)*(b-a) := by
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [(angle_sq hk hu).1,(angle_sq hk hu).2]
      push_cast; ring
    _ = _ := by
      rw [intervalIntegral.integral_add (g := fun u => (↑(u^(1/k)) : ℂ)*(b-a)) intervalIntegrable_const
          ((hc.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_const,
          intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,he,Complex.real_smul]
      have hp : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by positivity)
      push_cast; field_simp; ring

theorem mzi_mean {k : ℝ} (hk : 0 < k) (a b : ℂ) (i j : Fin 2) :
    average (fun u t =>
      ((mziT (angle k u) t)ᴴ * !![a,0;0,b] * mziT (angle k u) t) i j) =
      !![(a+k*b)/(k+1),0;0,(b+k*a)/(k+1)] i j := by
  have step (s : ℝ) :
      phaseMean (fun t => ((mziT s t)ᴴ * !![a,0;0,b] * mziT s t) i j) =
      phiDephase ((mziT s 0)ᴴ * !![a,0;0,b] * mziT s 0) i j := by
    rw [← dephase]
    have factor (t : ℝ) : mziT s t = mziT s 0 * phaseDiag t := by
      have hz : phaseDiag 0 = 1 := by ext r l; fin_cases r <;> fin_cases l <;> simp [phaseDiag]
      unfold mziT; rw [hz, Matrix.mul_one]
    apply congrArg phaseMean; funext t
    rw [factor t,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold average
  simp_rw [step,diagonal_markov_channel]
  fin_cases i <;> fin_cases j <;> simp
  · simpa using sample_mean hk a b
  · simpa [add_comm] using sample_mean hk b a

end
end PhotonicMesh.Sample
