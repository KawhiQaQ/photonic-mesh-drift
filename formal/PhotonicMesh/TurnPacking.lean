import PhotonicMesh.TurnEnergy
import PhotonicMesh.WallGlobal

/-! Pay for the four roles separately. Each role has disjoint events,
so an actual trajectory is charged at most four times. -/
namespace PhotonicMesh.Route
noncomputable section
open Finset PhotonicMesh.Bridge PhotonicMesh.Probe
variable {k r n c : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Ω]

def event (X : ℕ → Ω → ℕ) (h : ℕ) (y : ℕ → ℕ) : Finset Ω := by
  classical
  exact univ.filter (fun x => ∀ t ≤ h, X t x = y t)

lemma in_event {X : ℕ → Ω → ℕ} {h : ℕ} {y : ℕ → ℕ} {x : Ω}
    (hx : x ∈ event X h y) : ∀ t ≤ h, X t x = y t := (mem_filter.mp hx).2

structure Segment (n c h : ℕ) (μ : Ω → ℝ) (X : ℕ → Ω → ℕ) (Y : Ω → E)
    (F : ℕ → ℕ → E) : Prop where
  positive : ∀ x, 0 ≤ μ x
  atoms : ∀ y p : ℕ → ℕ, (∀ t < h, passes n (c+t) (p t) (y t) (y (t+1))) →
    ∑ x ∈ event X h y, μ x =
      ∏ t ∈ range h, transition (clementsK n (p t) (c+t)) (y t = y (t+1))
  reward : ∀ y p : ℕ → ℕ, (∀ t < h, passes n (c+t) (p t) (y t) (y (t+1))) →
    ∀ x ∈ event X h y, Y x = (1/2:ℝ) • ∑ t : Fin h, F t.val (p t.val)

variable {μ : Ω → ℝ} {X : ℕ → Ω → ℕ} {Y : Ω → E} {F : ℕ → ℕ → E}

def fee (z : Index k r) : ℝ := 1/(640*(r:ℝ)*(z.1.val+1))

lemma fee_sum (k r : ℕ) (hr : 0 < r) :
    ∑ z : Index k r, fee z = (r:ℝ)*(harmonic k:ℝ)/640 := by
  simp only [Index,fee,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (↑(r*r:ℕ):ℝ) * (1/(640*r*((j:ℝ)+1)))) (n:=k), Finset.mul_sum,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by push_cast; field_simp

def loss (P Q : ℕ → E) (X : ℕ → Ω → ℕ) (Y : Ω → E) (h : ℕ) (x : Ω) :=
  ‖Y x - (P (X 0 x) + Q (X h x))‖^2

theorem pay_role (seg : Segment n c (16*r) μ X Y F)
    (hl : 256*r*k ≤ c) (hu : 256*r*k+c+16*r ≤ n) (P Q : ℕ → E)
    (u v : ℕ) (h₁ : u ≤ 1) (h₂ : v ≤ 1) :
    ∑ z : Index k r, fee z * ‖error F P Q c z u v‖^2 ≤ avg μ (loss P Q X Y (16*r)) := by
  classical
  let A := fun z : Index k r => event X (16*r) (rail (shi c z u) (shs z u v))
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Index k r))) A := by
    intro i _ j _ hij
    refine disjoint_left.mpr (fun x hx hy => hij ?_)
    exact injective c u v h₁ h₂
      (((in_event hx) 0 (Nat.zero_le _)).symm.trans ((in_event hy) 0 (Nat.zero_le _)))
      (((in_event hx) _ le_rfl).symm.trans ((in_event hy) _ le_rfl))
  unfold avg
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.biUnion A))
    (fun x _ _ => mul_nonneg (seg.positive x) (sq_nonneg _)))
  rw [sum_biUnion dis]
  refine sum_le_sum fun z _ => ?_
  have hb := band hl hu z h₁ h₂
  have hp := fun t ht => (itinerary hb t ht).1
  have hm : fee z ≤ ∑ x ∈ A z, μ x := by
    unfold A
    rw [seg.atoms _ _ hp]
    exact ray_floor hb
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans ?_
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  unfold loss
  rw [seg.reward _ _ hp x hx,in_event hx 0 (Nat.zero_le _),in_event hx _ le_rfl]
  rfl

def power (F : ℕ → ℕ → E) (c : ℕ) (z : Index k r) :=
  qform (fun i j => inner ℝ (pair F c z i) (pair F c z j)) (Turn.signed (16*r))

theorem pay_window (seg : Segment n c (16*r) μ X Y F)
    (hl : 256*r*k ≤ c) (hu : 256*r*k+c+16*r ≤ n) (P Q : ℕ → E)
    (hr : 0 < r) {B : ℝ} (hb : ∀ z : Index k r, B ≤ power F c z) :
    (r:ℝ)*(harmonic k:ℝ)*B/40960 ≤ avg μ (loss P Q X Y (16*r)) := by
  have hsum := sum_le_sum (s:=univ) (fun (z : Index k r) _ =>
    mul_le_mul_of_nonneg_left (show B ≤ 16*(‖error F P Q c z 0 0‖^2 +
      ‖error F P Q c z 1 0‖^2 + ‖error F P Q c z 0 1‖^2 + ‖error F P Q c z 1 1‖^2) by
      have he := rectangle (error F P Q c z)
      rw [cancel,energy] at he
      have h := hb z
      unfold power at h
      linarith) (show 0 ≤ fee z by unfold fee; positivity))
  simp only [← sum_mul,fee_sum k r hr,show ∀ a b : ℝ, a*(16*b) = 16*(a*b) by
    intros;ring, mul_add,sum_add_distrib,← Finset.mul_sum] at hsum
  have hc := pay_role seg hl hu P Q
  linarith [hc 0 0 (by decide) (by decide),hc 1 0 (by decide) (by decide),
    hc 0 1 (by decide) (by decide),hc 1 1 (by decide) (by decide)]

end
end PhotonicMesh.Route
