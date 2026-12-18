import PhotonicMesh.GaussianWitness
import PhotonicMesh.MesoscopicAndScreens

/-! Physical coordinates of the Gaussian test. Weight w t p is half the
population of the gate on p,p+1, with zeros at unoccupied slots. -/
namespace PhotonicMesh.Probe
open Finset
noncomputable section
abbrev Grid (n : ℕ) := Fin n × Fin n

def time {n} (i : Grid n) : ℝ := (i.1.val:ℝ)/n
def height {n} (i : Grid n) : ℝ := ((i.2.val:ℝ)+1/2)/n

structure Cone {n} (j : ℕ) (w : Grid n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  left : ∀ i, w i ≠ 0 → j ≤ i.1.val + i.2.val + 1
  right : ∀ i, w i ≠ 0 → i.2.val ≤ j + i.1.val
  full : ∀ t : Fin n, t.val%2 = 1 → ∑ p, w (t,p) = 1/2
  mass : ∀ t : Fin n, ∑ p, w (t,p) ≤ 1/2

theorem cone_of_local {n} (U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (locality : ∀ t (k j : Fin n), k.val + 1 < j.val ∨ j.val + 1 < k.val → U t k j = 0)
    (j : Fin n) (w : Grid n → ℝ)
    (hnn : ∀ i, 0 ≤ w i)
    (active : ∀ i, w i ≠ 0 → ∃ r : Fin n, (r.val = i.2.val ∨ r.val = i.2.val+1) ∧
      meshPrefix U i.1.val j r ≠ 0)
    (full : ∀ t : Fin n, t.val%2 = 1 → ∑ p, w (t,p) = 1/2)
    (mass : ∀ t : Fin n, ∑ p, w (t,p) ≤ 1/2) : Cone j.val w := by
  refine ⟨hnn, ?_, ?_, full, mass⟩ <;> intro i h <;>
    obtain ⟨r,hr,hne⟩ := active i h <;>
    by_contra hbad <;> exact hne (mesh_light_cone U locality _ _ _ (by omega))

lemma cone_hot {n : ℕ} (hn : 64 ≤ n) {j : ℕ} (hj : j < n/32)
    {w : Grid n → ℝ} (h : Cone j w) :
    (n:ℝ)/128 ≤ ∑ i, if time i + height i ≤ 1/4 then w i else 0 := by
  let col (t : Fin n) := ∑ p : Fin n,
    if time (t,p) + height (t,p) ≤ 1/4 then w (t,p) else 0
  let pick (s : Fin (n/32)) : Fin n := ⟨2*s.val + 1, by omega⟩
  have inj : Function.Injective pick := by
    intro a b hab
    have := congrArg Fin.val hab
    dsimp [pick] at this
    exact Fin.ext (by omega)
  have cp (s : Fin (n/32)) : col (pick s) = 1/2 := by
    rw [← h.full (pick s) (by dsimp [pick]; omega)]
    refine sum_congr rfl ?_
    intro p _
    by_cases hw : w (pick s, p) = 0
    · simp [hw]
    have hbound := h.right (pick s, p) hw
    dsimp only [pick] at hbound
    have hnat : 4 * (2*s.val+1+p.val) + 2 ≤ n := by omega
    have hr : (4:ℝ)*(2*s.val+1+p.val) + 2 ≤ n := by exact_mod_cast hnat
    apply ite_eq_left
    unfold time height
    dsimp only [pick]
    rw [← add_div, div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    push_cast
    linarith
  have hnn (i) : 0 ≤ col i := by
    unfold col
    exact sum_nonneg fun _ _ => by split; exact h.nonneg _; exact le_rfl
  rw [Fintype.sum_prod_type]
  change _ ≤ ∑ t, col t
  calc
    _ ≤ (↑(n/32 : ℕ):ℝ) * (1/2) := by
      have hnat : n ≤ 64 * (n/32) := by omega
      have hr : (n:ℝ) ≤ 64 * (↑(n/32 : ℕ):ℝ) := by exact_mod_cast hnat
      linarith
    _ = ∑ t ∈ univ.image pick, col t := by
      rw [sum_image inj.injOn]; simp [cp]
    _ ≤ ∑ t, col t := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnn i)

lemma cone_cold {n : ℕ} (hn : 64 ≤ n) {j : ℕ} (hj : j < n/32)
    {w : Grid n → ℝ} (h : Cone (n-1-j) w) (i : Grid n) (hwi : w i ≠ 0) :
    1/2 ≤ time i + height i := by
  have h' := h.left i hwi
  have hnat : n ≤ 2*(i.1.val+i.2.val) := by omega
  have hr : (n:ℝ) ≤ 2*((i.1.val:ℝ)+i.2.val) := by exact_mod_cast hnat
  unfold time height
  rw [← add_div, le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

lemma cone_mass {n j : ℕ} {w : Grid n → ℝ} (h : Cone j w) :
    ∑ i, w i ≤ (n:ℝ)/2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin n, (1/2:ℝ) := sum_le_sum fun t _ => h.mass t
    _ = _ := by simp; ring

theorem chip_gauss {n} (hn : 64 ≤ n)
    (w v : Fin (n/32) → Grid n → ℝ) (z : Grid n → ℝ)
    (hotCone : ∀ j, Cone j.val (w j)) (coldCone : ∀ j, Cone (n-1-j.val) (v j))
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hd : 128 ≤ a*(R/2-1)) :
    (n:ℝ)^3 * (radius a R)^2 / 8388608 ≤ pairCost (gauss a time height) w v z := by
  have hm : (n:ℝ)/64 ≤ (↑(n/32 : ℕ):ℝ) := by
    have hnat : n ≤ 64 * (n/32) := by omega
    have hr : (n:ℝ) ≤ 64 * (↑(n/32 : ℕ):ℝ) := by exact_mod_cast hnat
    linarith
  have h := sum_le_sum (s:=univ) fun j =>
    fun _ => pair_probe time height (w j) (v j) z (Nat.cast_nonneg n) ha hR hd
      (fun i => by unfold time; positivity) (fun i => by unfold height; positivity)
      (hotCone j).nonneg (coldCone j).nonneg (cone_hot hn j.isLt (hotCone j))
      (cone_cold hn j.isLt (coldCone j)) (cone_mass (coldCone j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  unfold pairCost
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg ((n:ℝ)*radius a R/256))]

end
end PhotonicMesh.Probe
