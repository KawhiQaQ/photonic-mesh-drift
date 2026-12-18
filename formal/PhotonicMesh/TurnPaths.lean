import PhotonicMesh.Dissipation
import PhotonicMesh.OneTurn

/-! A disjoint collection of single-turn itineraries. Arithmetic bands
give a harmonic series directly, without first taking dyadic annuli. -/
namespace PhotonicMesh.Route
open Finset
noncomputable section

def rail (i s t : ℕ) := if t ≤ s then i+t else i+2*s+1-t
def slot (i s t : ℕ) := min (i+t) (i+2*s-t)

def passes (n c : ℕ) (p l r : ℕ) : Prop :=
  p+1 < n ∧ (c+p)%2 = 1 ∧ (l=p ∨ l=p+1) ∧ (r=p ∨ r=p+1)

def transition (k : ℕ) (bar : Prop) [Decidable bar] : ℝ :=
  if bar then 1/(1+k) else (k:ℝ)/(1+k)

abbrev Index (k r : ℕ) := Fin k × Fin r × Fin r

variable {k r : ℕ}

def base (c : ℕ) (z : Index k r) := 128*r*(z.1.val+1)+2*z.2.1.val+(c+1)%2
def turn (z : Index k r) := 6*r + z.2.2.val

def shi (c : ℕ) (z : Index k r) (u : ℕ) := base c z + 2*r*u
def shs (z : Index k r) (u v : ℕ) := turn z + r*v - r*u

structure Band (n c r a i s : ℕ) : Prop where
  size : 0 < r
  innerL : 128*r*(a+1) ≤ i
  innerR : i ≤ 128*r*(a+1) + 4*r
  middleL : 256*r*(a+1) ≤ c
  middleR : 256*r*(a+1)+c+16*r ≤ n
  parity : (c+i)%2 = 1
  stay : s < 16*r

lemma band {n c : ℕ} (hl : 256*r*k ≤ c) (hu : 256*r*k+c+16*r ≤ n)
    (z : Index k r) {u v : ℕ} (h₁ : u ≤ 1) (h₂ : v ≤ 1) :
    Band n c r z.1.val (shi c z u) (shs z u v) := by
  have hr := z.2.1.isLt
  have ht := z.2.2.isLt
  have ha := Nat.mul_le_mul_left (256*r) z.1.isLt
  rw [Nat.succ_eq_add_one] at ha
  have hru : r*u ≤ r := by simpa using Nat.mul_le_mul_left r h₁
  have hrv : r*v ≤ r := by simpa using Nat.mul_le_mul_left r h₂
  unfold shi shs base turn
  rw [mul_assoc 2 r u]
  constructor <;> try omega
  rw [show 128*r*(z.1.val+1) = 2*(64*r*(z.1.val+1)) by ring]
  omega

variable {n c a i s : ℕ}

lemma itinerary (h : Band n c r a i s) (t : ℕ) (ht : t < 16*r) :
    passes n (c+t) (slot i s t) (rail i s t) (rail i s (t+1)) ∧
    (rail i s t = rail i s (t+1) ↔ t=s) ∧
    32*r ≤ clementsK n (slot i s t) (c+t) ∧
    1+clementsK n (slot i s t) (c+t) ≤ 320*r*(a+1) := by
  obtain ⟨hr,hi,hi',hc,hc',hp,hs⟩ := h
  have hm : r ≤ r*(a+1) := Nat.le_mul_of_pos_right r (by omega)
  rw [mul_assoc 128] at hi hi'
  rw [mul_assoc 256] at hc hc'
  rw [mul_assoc 320]
  unfold passes slot rail clementsK
  split_ifs <;> omega

lemma geometric_floor {x : ℝ} (_hx : 0 ≤ x) (hu : x ≤ 1) (h : ℕ) :
    1-(h:ℝ)*x ≤ (1-x)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sq_nonneg x)]

def chance (n c r i s : ℕ) :=
  ∏ t ∈ range (16*r), transition (clementsK n (slot i s t) (c+t)) (rail i s t = rail i s (t+1))

theorem ray_floor (h : Band n c r a i s) :
    1/(640*(r:ℝ)*(a+1)) ≤ chance n c r i s := by
  classical
  have hr := h.size
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  let q : ℝ := 1/(32*r)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by unfold q; field_simp; linarith
  have hg : (1:ℝ)/2 ≤ (1-q)^(16*r) := by
    refine le_trans ?_ (geometric_floor hq hq' (16*r))
    unfold q
    push_cast
    field_simp
    linarith
  let b : ℝ := 1/(320*r*(a+1))
  have hb : 0 ≤ b := by unfold b; positivity
  have hsm : s ∈ range (16*r) := mem_range.mpr h.stay
  calc
    _ = 1/2*b := by unfold b; field_simp; ring
    _ ≤ (1-q)^(16*r)*b := mul_le_mul_of_nonneg_right hg hb
    _ = ∏ t ∈ range (16*r), ((1-q) * (if t=s then b else 1)) := by
      rw [prod_mul_distrib,prod_const,card_range,prod_ite_eq',ite_eq_left hsm]
    _ ≤ _ := by
      unfold chance
      apply Finset.prod_le_prod₀
      · intro t _
        exact mul_nonneg (sub_nonneg.mpr hq') (by split <;> linarith)
      intro t ht
      obtain ⟨_,he,hl,hu⟩ := itinerary h _ (mem_range.mp ht)
      let d := clementsK n (slot i s t) (c+t)
      have hlo : 32*(r:ℝ) ≤ d := by exact_mod_cast hl
      have hhi : 1+(d:ℝ) ≤ 320*r*(a+1) := by exact_mod_cast hu
      unfold transition
      simp only [he]
      split
      · exact (mul_le_of_le_one_left hb (by linarith : 1-q ≤ 1)).trans
          (one_div_le_one_div_of_le (by positivity) hhi)
      · rw [mul_one]
        change 1-q ≤ (d:ℝ)/(1+d)
        have hh : 1/(1+(d:ℝ)) ≤ q :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsum : 1/(1+(d:ℝ)) + d/(1+(d:ℝ)) = 1 := by field_simp
        linarith

lemma base_inj (c : ℕ) {x y : Index k r} (he : base c x = base c y) :
    x.1 = y.1 ∧ x.2.1 = y.2.1 := by
  have ha := x.2.1.isLt
  have hb := y.2.1.isLt
  unfold base at he
  have hh : x.1.val = y.1.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := Nat.mul_le_mul_left (128*r) h
      rw [Nat.succ_eq_add_one] at hh
      rw [Nat.mul_add (128*r) y.1.val 1,mul_one] at he
      omega
    · have hh := Nat.mul_le_mul_left (128*r) h
      rw [Nat.succ_eq_add_one] at hh
      rw [Nat.mul_add (128*r) x.1.val 1,mul_one] at he
      omega
  rw [hh] at he
  exact ⟨Fin.ext hh,Fin.ext (by omega)⟩

theorem injective (c u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {x y : Index k r}
    (h0 : rail (shi c x u) (shs x u v) 0 = rail (shi c y u) (shs y u v) 0)
    (h1 : rail (shi c x u) (shs x u v) (16*r) = rail (shi c y u) (shs y u v) (16*r)) :
    x = y := by
  simp only [rail,Nat.zero_le,↓reduceIte,add_zero,shi] at h0
  have he := Nat.add_right_cancel h0
  obtain ⟨he₁,he₂⟩ := base_inj c he
  have hr : r ≤ r*(x.1.val+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hx := x.2.2.isLt
  have hy := y.2.2.isLt
  have hu' : r*u ≤ r := by simpa using Nat.mul_le_mul_left r hu
  have hv' : r*v ≤ r := by simpa using Nat.mul_le_mul_left r hv
  have hbase : 128*r ≤ base c x := by
    unfold base
    rw [mul_assoc 128]
    omega
  unfold rail shi shs turn at h1
  rw [← he] at h1
  exact Prod.ext he₁ (Prod.ext he₂ (Fin.ext (by split_ifs at h1 <;> omega)))

end
end PhotonicMesh.Route
