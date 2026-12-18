import PhotonicMesh.TurnGlobal
import PhotonicMesh.ScaleFactors

/-! Bring the three concrete covariance energies to r² times their
respective scale factors, using a band of width 16r/n for rough fields. -/
namespace PhotonicMesh.Scale
open PhotonicMesh.Probe PhotonicMesh.Turn PhotonicMesh.Route Real
noncomputable section

def coefficient (a : ℝ) := (exp (-5*a)*a/2)^2
def exponential (a : ℝ) := exp (-4)*coefficient (a^2)/(16*gaussianMass)
def screened (a b : ℝ) := exp (-4-b^2)*coefficient a/512

variable {r : ℕ} {a N b D : ℝ}

lemma regular_positive (ha : 0 < a) (b : ℝ) :
    0 < coefficient a ∧ 0 < exponential a ∧ 0 < screened a b := by
  unfold exponential screened coefficient gaussianMass
  constructor
  · positivity
  constructor <;> positivity

lemma gauss_floor (ha : 0 < a) (hn : 0 < N) (hr : (↑(16*r:ℕ):ℝ) ≤ N) :
    floorAt r (fun s => gauss a (xx (16*r) s N) (yy (16*r) s r N 1))
      (coefficient a * (r:ℝ)^2 * ((r:ℝ)/N)^2) := by
  rw [show coefficient a * (r:ℝ)^2 * ((r:ℝ)/N)^2 = floorPower r N 1 a by
    unfold coefficient floorPower;ring]
  exact gaussian_price ha hn hr

lemma exp_floor (ha : 0 < a) (hn : 0 < N) (hr : (↑(16*r:ℕ):ℝ) ≤ N) (hp : 0 < r) :
    floorAt r (fun s => laplace a (xx (16*r) s N) (yy (16*r) s r N (16*r/N)))
      (exponential a * (r:ℝ)^2 * ((r:ℝ)/N)) := by
  push_cast at hr
  have he : exponential a * (r:ℝ)^2 * ((r:ℝ)/N) =
      (16*r/N) * exp (-4) * floorPower r N (16*r/N) (a^2) / gaussianMass := by
    unfold exponential coefficient floorPower
    have : 0 < gaussianMass := by unfold gaussianMass; positivity
    field_simp
  rw [he]
  exact laplace_price ha hn (by positivity) (by push_cast;exact le_rfl) (div_le_one_of_le₀ hr hn.le)

lemma heat_floor (ha : 0 < a) (hn : 0 < N) (hr : (↑(16*r:ℕ):ℝ) ≤ N)
    (hp : 0 < r) (hb : 0 < b) (hd : 0 < D) :
    floorAt r (fun s i j => mix (Heat.weight (b/N)) a (xx (16*r) s N)
      (yy (16*r) s r N (16*r/N)) i j / D)
      (screened a b * (r:ℝ)^2 * D⁻¹) := by
  push_cast at hr
  have he : screened a b * (r:ℝ)^2 * D⁻¹ =
      exp (-4-b^2)/2 * floorPower r N (16*r/N) a / D := by
    unfold screened coefficient floorPower
    field_simp
    ring
  have hm : 1 ≤ N*(16*r/N) := by
    rw [mul_div_cancel₀ _ hn.ne']
    exact_mod_cast (by omega : 1 ≤ 16*r)
  rw [he]
  exact thermal_price ha hn (by positivity) (by push_cast;exact le_rfl)
    (div_le_one_of_le₀ hr hn.le) hm hb hd

end
end PhotonicMesh.Scale
