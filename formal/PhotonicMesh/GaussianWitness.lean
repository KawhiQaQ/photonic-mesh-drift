import Mathlib

/-! Explicit witness for Gaussian covariance.  Expanding around a point outside
the device avoids an appeal to density of a reproducing-kernel space. -/
namespace PhotonicMesh.Probe
noncomputable section
open Finset Real
variable {ι : Type*} [Fintype ι]

def qform (K : ι → ι → ℝ) (w : ι → ℝ) := ∑ i, ∑ j, w i * w j * K i j

def nonnegative (K : ι → ι → ℝ) := ∀ w, 0 ≤ qform K w

def tilt (K : ι → ι → ℝ) (x : ι → ℝ) (a : ℝ) :=
  fun i j => K i j * Real.exp (a * x i * x j)

lemma tilt_ge {K : ι → ι → ℝ} (hK : nonnegative K) (x w : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    qform K w ≤ qform (tilt K x a) w := by
  let t (i j : ι) (r : ℕ) := (w i * w j * K i j) * ((a*x i*x j)^r / (r.factorial:ℝ))
  let v (r : ℕ) := ∑ i, ∑ j, t i j r
  have term (i j : ι) :
      HasSum (t i j) (w i * w j * tilt K x a i j) := by
    unfold tilt
    rw [← mul_assoc, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a*x i*x j)).mul_left _
  have hs : HasSum v (qform (tilt K x a) w) := by
    unfold v qform
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    exact fun j _ => term i j
  have nn (r : ℕ) : 0 ≤ v r := by
    have hv : v r = (a^r / (r.factorial:ℝ)) * qform K (fun i => w i * (x i)^r) := by
      unfold v qform
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold t
      rw [mul_pow, mul_pow]
      ring
    rw [hv]
    exact mul_nonneg (by positivity) (hK _)
  have h0 : v 0 = qform K w := by simp [v, t, qform]
  rw [← h0, ← hs.tsum_eq]
  exact hs.summable.le_tsum 0 (fun j _ => nn j)

def gauss (a : ℝ) (x y : ι → ℝ) (i j : ι) :=
  Real.exp (-a*((x i - x j)^2 + (y i - y j)^2))

def witness (a R x y : ℝ) := Real.exp (-a*((x+R)^2 + (y+R)^2))

theorem gauss_lower (x y w : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (R : ℝ) :
    (∑ i, w i * witness a R (x i) (y i))^2 ≤ qform (gauss a x y) w := by
  let z i := w i * witness a R (x i) (y i)
  let X i := x i + R
  let Y i := y i + R
  let base : ι → ι → ℝ := fun _ _ => 1
  have h0 (v : ι → ℝ) : qform base v = (∑ i, v i)^2 := by
    simp [qform, base, sq, sum_mul_sum]
  have hbase : nonnegative base := by intro v; rw [h0]; positivity
  have h1 : nonnegative (tilt base X (2*a)) :=
    fun v => (hbase v).trans (tilt_ge hbase X v (by positivity))
  change (∑ i, z i)^2 ≤ _
  rw [← h0]
  refine (tilt_ge hbase X z (a:=2*a) (by positivity)).trans
    ((tilt_ge h1 Y z (a:=2*a) (by positivity)).trans ?_)
  suffices hh : qform (tilt (tilt base X (2*a)) Y (2*a)) z = qform (gauss a x y) w from hh.le
  unfold qform
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [z, tilt, base, X, Y, witness, gauss, one_mul]
  rw [mul_mul_mul_comm (w i) _ (w j), mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem gauss_nonnegative (x y : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    nonnegative (gauss a x y) :=
  fun w => (sq_nonneg _).trans (gauss_lower x y w ha 0)


def radius (a R : ℝ) := Real.exp (-a*(2*R^2 + R/2 + 1))

lemma hot {x y a R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1/4)
    (ha : 0 ≤ a) (hR : 0 ≤ R) :
    radius a R ≤ witness a R x y := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  nlinarith [mul_le_mul_of_nonneg_left h hR, mul_nonneg hx hy]

lemma cold {x y a R : ℝ} (h : 1/2 ≤ x+y) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (hd : 128 ≤ a*(R/2-1)) :
    witness a R x y * 128 ≤ radius a R := by
  have h₀ : 128 ≤ Real.exp (a*(R/2-1)) := by linarith [Real.add_one_le_exp (a*(R/2-1))]
  refine (mul_le_mul_of_nonneg_left h₀ (by unfold witness; positivity : 0 ≤ witness a R x y)).trans ?_
  unfold witness radius
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht : 2*R^2+R ≤ (x+R)^2 + (y+R)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h hR, sq_nonneg x, sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left ht ha]

/-- Only a hot early column window and the full backward cone of a cold port
enter. The center vector can be any projected common phase. -/
theorem pair_probe (x y w v z : ι → ℝ) {n a R : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hR : 0 ≤ R) (hd : 128 ≤ a*(R/2-1))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hm : n/128 ≤ ∑ i, if x i + y i ≤ 1/4 then w i else 0)
    (hc : ∀ i, v i ≠ 0 → 1/2 ≤ x i + y i) (hvc : ∑ i, v i ≤ n/2) :
    (n*radius a R/256)^2 ≤ 2*(qform (gauss a x y) (w-z) + qform (gauss a x y) (v-z)) := by
  let f i := witness a R (x i) (y i)
  have hr : 0 < radius a R := Real.exp_pos _
  have hh : n/128 * radius a R ≤ ∑ i, w i * f i := by
    apply (mul_le_mul_of_nonneg_right hm hr.le).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    split
    · exact mul_le_mul_of_nonneg_left (hot (hx i) (hy i) (by assumption) ha hR) (hw i)
    · rw [zero_mul]
      exact mul_nonneg (hw i) (Real.exp_pos _).le
  have hl : (∑ i, v i * f i) * 128 ≤ n/2 * radius a R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hvc hr.le)
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    by_cases he : v i = 0
    · simp [he]
    · exact mul_le_mul_of_nonneg_left (cold (hc i he) ha hR hd) (hv i)
  have diff : n*radius a R/256 ≤ (∑ i, (w-z) i * f i) - ∑ i, (v-z) i * f i := by
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
    linarith
  have hc₁ := gauss_lower x y (w-z) ha R
  have hc₂ := gauss_lower x y (v-z) ha R
  have bound := pow_le_pow_left₀ (by positivity) diff 2
  unfold f at *
  nlinarith [sq_nonneg ((∑ i, (w-z) i * witness a R (x i) (y i)) +
    (∑ i, (v-z) i * witness a R (x i) (y i)))]

def pairCost {m : ℕ} (K : ι → ι → ℝ) (w v : Fin m → ι → ℝ) (z : ι → ℝ) :=
  ∑ j, (qform K (w j-z) + qform K (v j-z))

theorem cubic {m : ℕ} (x y : ι → ℝ) (w v : Fin m → ι → ℝ) (z : ι → ℝ)
    {n a R : ℝ} (hn : 0 ≤ n) (hm : n/32 ≤ (m:ℝ))
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hd : 128 ≤ a*(R/2-1))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ j i, 0 ≤ w j i) (hv : ∀ j i, 0 ≤ v j i)
    (hhot : ∀ j, n/128 ≤ ∑ i, if x i + y i ≤ 1/4 then w j i else 0)
    (hc : ∀ j i, v j i ≠ 0 → 1/2 ≤ x i + y i) (hvc : ∀ j, ∑ i, v j i ≤ n/2) :
    n^3 * (radius a R)^2 / 4194304 ≤ pairCost (gauss a x y) w v z := by
  have h := sum_le_sum (s:=univ) fun j _ =>
    pair_probe x y (w j) (v j) z hn ha hR hd hx hy (hw j) (hv j) (hhot j) (hc j) (hvc j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  unfold pairCost
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (n*radius a R/256))]

end
end PhotonicMesh.Probe
