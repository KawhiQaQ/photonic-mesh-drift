import PhotonicMesh.WeakLoss
/-! A gate is the sum of its bypass and active blocks. All entries of
the active block receive the same complex amplitude multiplier. -/
open Filter Topology Complex Matrix
noncomputable section
namespace PhotonicMesh.Loss
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev Stage (ι : Type*) := Mat ι × Mat ι

def transfer (c : ℂ) (t : ℝ) : List (Stage ι) → Mat ι
  | [] => 1
  | g::gs => (g.1 + (exp (c*t)) • g.2) * transfer c t gs

def base (l : List (Stage ι)) := transfer 0 0 l

def tangent : List (Stage ι) → Mat ι
  | [] => 0
  | g::gs => g.2 * base gs + (g.1 + g.2) * tangent gs

def entries (A : Mat ι) (i : ι × ι) := A i.1 i.2

lemma ideal (l : List (Stage ι)) (c : ℂ) : transfer c 0 l = base l := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    rw [transfer,ih]
    simp [base,transfer]

lemma product_derivative (l : List (Stage ι)) (c : ℂ) (i j : ι) :
    HasDerivAt (fun t => transfer c t l i j) (c*tangent l i j) 0 := by
  induction l generalizing i with
  | nil => simpa [transfer,tangent] using hasDerivAt_const (0:ℝ) ((1:Mat ι) i j)
  | cons g gs ih =>
    have hs : HasDerivAt (fun t : ℝ => exp (c*t)) c 0 := by
      simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul c).cexp.comp_ofReal (z:=0))
    have term (r : ι) : HasDerivAt
        (fun t : ℝ => (g.1 i r + exp (c*t)*g.2 i r) * transfer c t gs r j)
        (c*(g.2 i r*base gs r j + (g.1 i r+g.2 i r)*tangent gs r j)) 0 := by
      convert ((hs.mul_const (g.2 i r)).const_add (g.1 i r)).fun_mul (ih r) using 1
      simp [ideal]
      ring
    simp only [transfer,tangent,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun r _ => term r)

omit [DecidableEq ι] in
lemma scaled (u d : ι → ℂ) (c : ℂ) :
    curvature u (fun i => c*d i) = normSq c * curvature u d := by
  have hov : ov u (fun i => c*d i) = c*ov u d := by
    simp only [ov,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [curvature,hov,power,map_mul,← Finset.mul_sum]
  ring

def wave (l : List (Stage ι)) (c : ℂ) (t : ℝ) := entries (transfer c t l)

theorem loss_duality (l : List (Stage ι)) (hu : 0 < power (entries (base l)))
    (hp : ∀ t, power (wave l (I/2) t) = power (entries (base l))) :
    let u := entries (base l)
    let q := curvature u (entries (tangent l)) / 4
    Tendsto (fun t => power u * (1 - fidelity u (wave l (-1) t)) / (4*t^2))
      (𝓝[≠] (0:ℝ)) (𝓝 q) ∧
    Tendsto (fun t => dist2 u (wave l (I/2) t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 q) := by
  have h (c : ℂ) : wave l c 0 = entries (base l) := by rw [wave,ideal]
  have deriv (c : ℂ) (i : ι × ι) : HasDerivAt (fun t => wave l c t i)
      (c*entries (tangent l) i) 0 := product_derivative l c _ _
  constructor
  · have H := (weak_loss _ _ (deriv (-1)) (by rwa [h])).div_const 4
    rw [h,scaled,show normSq (-1) = 1 by simp,one_mul] at H
    simpa only [div_div_eq_mul_div,div_div, mul_comm (4:ℝ)] using H
  · have H := weak_phase _ _ (deriv (I/2)) (by rwa [h]) (by intro t; rw [h,hp])
    rw [h,scaled,show normSq (I/2) = 1/4 by simp [Complex.normSq_apply]; norm_num] at H
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using H
end PhotonicMesh.Loss
