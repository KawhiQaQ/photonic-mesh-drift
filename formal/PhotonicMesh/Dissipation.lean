import PhotonicMesh.ClementsExact

/-! A finite, nonasymptotic obstruction. The two rails adjacent to the top
bypass carry a local balance that charges every missed even column. Arbitrary
spatial covariance is permitted. -/
namespace PhotonicMesh.Budget
noncomputable section
open Finset

abbrev Profile := ℕ → ℕ → ℝ

def mix (k : ℕ) (x y : ℝ) := (x + k*y)/(1+k)
def diss (k : ℕ) (x y : ℝ) := 2*k*(x-y)^2/(1+k)^2

lemma diss_nn (k : ℕ) (x y : ℝ) : 0 ≤ diss k x y := by unfold diss; positivity

/-- Each port has unit marginal mass in the N-scaled path norm. The incoming
second moments are m and n. The reward r is common to the two outgoing rails.
The increment of second moment minus squared conditional mean is independent
of all deterministic rail shifts (incorporated in x and y). -/
lemma local_variance (k : ℕ) (x y m n r : ℝ) :
    (mix k m n + 2*r*mix k x y + r^2 - (mix k x y + r)^2) +
    (mix k n m + 2*r*mix k y x + r^2 - (mix k y x + r)^2) =
    (m-x^2)+(n-y^2)+diss k x y := by
  unfold mix diss
  field_simp
  ring

def active (m c p : ℕ) := p+1 < 2*m ∧ (c+p)%2 = 1
instance (m c p : ℕ) : Decidable (active m c p) := by unfold active; infer_instance

/-- v is the mean just before the screen at time c. cmd is its signed phase.
f c p is the normalized common phase error before the factor 1/2. -/
structure Transport (m : ℕ) (S : Finset ℕ) (v cmd f : Profile) : Prop where
  start : ∀ i, v 0 i = 0
  absent : ∀ c, c ∉ S → ∀ i, cmd c i = 0
  bypass : ∀ j < m, v (2*j+1) 0 = v (2*j) 0 + cmd (2*j) 0
  block : ∀ c < 2*m, ∀ p, active m c p →
    let x := v c p + cmd c p
    let y := v c (p+1) + cmd c (p+1)
    let k := clementsK (2*m) p c
    v (c+1) p = mix k x y + f c p / 2 ∧
    v (c+1) (p+1) = mix k y x + f c p / 2

def cost (m : ℕ) (v cmd : Profile) (c : ℕ) :=
  ∑ p ∈ range (2*m), if active m c p then diss (clementsK (2*m) p c)
    (v c p + cmd c p) (v c (p+1) + cmd c (p+1)) else 0

def risk (m : ℕ) (v cmd : Profile) (z : ℝ) :=
  (∑ j ∈ range m, (cost m v cmd (2*j) + cost m v cmd (2*j+1))) +
  ∑ i ∈ range (2*m), (v (2*m) i + cmd (2*m) i - z)^2

def missed (S : Finset ℕ) (j : ℕ) := j ∉ S.image (fun i => i/2)
instance (S : Finset ℕ) (j : ℕ) : Decidable (missed S j) := by unfold missed; infer_instance

lemma one_term (m : ℕ) (v cmd : Profile) (c p : ℕ) (h : active m c p) :
    diss (clementsK (2*m) p c) (v c p + cmd c p) (v c (p+1) + cmd c (p+1))
    ≤ cost m v cmd c := by
  have hp : p ∈ range (2*m) := mem_range.mpr (lt_trans (Nat.lt_succ_self _) h.1)
  unfold cost
  let f := fun i => if active m c i then diss (clementsK (2*m) i c)
    (v c i + cmd c i) (v c (i+1) + cmd c (i+1)) else 0
  have hh (i) (_ : i ∈ range (2*m)) : 0 ≤ f i := by
    unfold f
    split
    · exact diss_nn _ _ _
    · exact le_rfl
  exact le_trans (show _ ≤ f p from (ite_eq_left h).symm.le) (single_le_sum hh hp)

lemma even_bound {k : ℕ} (hk : k ≤ 4) (x y : ℝ) :
    12 * (x - mix k x y)^2 ≤ 30 * diss k x y := by
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  unfold mix diss
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ 60-12*(k:ℝ) by linarith)
    (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (x-y)))]

lemma odd_bound {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ 2) (x y : ℝ) :
    12 * (x-y)^2 + 12 * (mix k x y - mix k y x)^2 ≤ 30 * diss k x y := by
  interval_cases k <;> norm_num [mix,diss] <;> nlinarith [sq_nonneg (x-y)]

lemma three (x y z : ℝ) : (2*(x+y-z))^2 ≤ 12*x^2 + 12*y^2 + 12*z^2 := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x+z),sq_nonneg (y+z)]

def contrast (v : Profile) (j : ℕ) := (v (2*j) 0 - v (2*j) 1)^2

variable {m : ℕ} {S : Finset ℕ} {v cmd f : Profile}

theorem pair_balance (hm : 2 ≤ m) (tr : Transport m S v cmd f) {j : ℕ} (hj : j < m) :
    (if missed S j then (f (2*j) 1)^2 else 0) + 12 * contrast v (j+1) ≤
    12 * contrast v j + 30 * (cost m v cmd (2*j) + cost m v cmd (2*j+1)) := by
  have he : active m (2*j) 1 := by unfold active; omega
  have ho : active m (2*j+1) 0 := by unfold active; omega
  have h₁ : 1 ≤ clementsK (2*m) 0 (2*j+1) := by unfold clementsK; omega
  have h₂ : clementsK (2*m) 0 (2*j+1) ≤ 2 := by unfold clementsK; omega
  have h₄ : clementsK (2*m) 1 (2*j) ≤ 4 := by unfold clementsK; omega
  let X := v (2*j+1) 0 + cmd (2*j+1) 0
  let Y := v (2*j+1) 1 + cmd (2*j+1) 1
  have odd : 12*(X-Y)^2 + 12*contrast v (j+1) ≤ 30*cost m v cmd (2*j+1) := by
    have o := tr.block (2*j+1) (by omega) 0 ho
    unfold contrast
    rw [show 2*(j+1) = 2*j+1+1 by omega, o.1, o.2,add_sub_add_right_eq_sub]
    exact (odd_bound h₁ h₂ X Y).trans
      (mul_le_mul_of_nonneg_left (one_term _ _ _ _ _ ho) (by norm_num))
  have even := one_term m v cmd _ _ he
  split
  next h =>
    have h0 : 2*j ∉ S := fun ht => h (mem_image.mpr ⟨2*j, ht, by omega⟩)
    have h1 : 2*j+1 ∉ S := fun ht => h (mem_image.mpr ⟨2*j+1, ht, by omega⟩)
    have e := (tr.block (2*j) (by omega) 1 he).1
    let q := mix (clementsK (2*m) 1 (2*j)) (v (2*j) 1) (v (2*j) 2)
    have eq : f (2*j) 1 =
        2*((v (2*j) 0 - v (2*j) 1)+(v (2*j) 1-q)-(X-Y)) := by
      unfold X Y
      simp only [tr.bypass j hj, tr.absent _ h0,tr.absent _ h1,add_zero] at e ⊢
      unfold q
      linarith
    simp only [tr.absent _ h0, add_zero] at even
    have e' : 12*(v (2*j) 1-q)^2 ≤ 30*cost m v cmd (2*j) :=
      (even_bound h₄ _ _).trans (mul_le_mul_of_nonneg_left even (by norm_num))
    rw [eq]
    unfold contrast at *
    linarith [three (v (2*j) 0 - v (2*j) 1) (v (2*j) 1-q) (X-Y)]
  next =>
    have hpos : 0 ≤ cost m v cmd (2*j) := (diss_nn _ _ _).trans even
    unfold contrast at *
    nlinarith [sq_nonneg (X-Y),sq_nonneg (v (2*j) 0-v (2*j) 1)]

theorem deterministic (hm : 2 ≤ m) (tr : Transport m S v cmd f) (z : ℝ) :
    (∑ j ∈ range m, if missed S j then (f (2*j) 1)^2 else 0) ≤ 30 * risk m v cmd z := by
  have sum := sum_le_sum (s:=range m) fun j hj => pair_balance hm tr (mem_range.mp hj)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at sum
  have tel : (∑ j ∈ range m, contrast v (j+1)) + contrast v 0 =
      (∑ j ∈ range m, contrast v j) + contrast v m := by
    rw [← sum_range_succ', ← sum_range_succ]
  have h0 : contrast v 0 = 0 := by simp [contrast,tr.start]
  have h1 : 0 ≤ contrast v m := sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ range (2*m), (v (2*m) i + cmd (2*m) i - z)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold risk
  linarith



/-- The index can enumerate a finite ensemble, or the columns of any covariance
square root for a linear controller. Neither independence nor nonsingularity
of the field covariance is required. -/
theorem finite_budget {ι : Type*} [Fintype ι] (hm : 2 ≤ m)
    (v cmd f : ι → Profile) (z : ι → ℝ)
    (tr : ∀ l, Transport m S (v l) (cmd l) (f l))
    (unit : ∀ j < m, ∑ l, (f l (2*j) 1)^2 = 1) :
    (m:ℝ) - S.card ≤ 30 * ∑ l, risk m (v l) (cmd l) (z l) := by
  have hh := sum_le_sum (s:=univ) fun l _ => deterministic hm (tr l) (z l)
  rw [← mul_sum, sum_comm] at hh
  refine le_trans ?_ hh
  let D := S.image (fun i => i/2)
  have he : (∑ j ∈ range m, ∑ l, if missed S j then (f l (2*j) 1)^2 else 0) =
      (((range m) \ D).card : ℝ) := by
    calc
      _ = ∑ j ∈ range m, if missed S j then (1:ℝ) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        by_cases h : missed S j
        · simp [h,unit j (mem_range.mp hj)]
        · simp [h]
      _ = _ := by
        rw [← sum_filter]
        have heq : (range m).filter (missed S) = (range m) \ D := by
          ext i; simp [missed,D]
        rw [heq,sum_const,nsmul_eq_mul,mul_one]
  rw [he, sub_le_iff_le_add]
  have hc : D.card ≤ S.card := card_image_le
  have heq := card_sdiff_add_card_inter (range m) D
  have ht : ((range m) ∩ D).card ≤ D.card := card_le_card inter_subset_right
  rw [card_range] at heq
  exact_mod_cast (show m ≤ ((range m) \ D).card + S.card by omega)

end
end PhotonicMesh.Budget
