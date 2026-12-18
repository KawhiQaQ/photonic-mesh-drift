import PhotonicMesh.PhysicalFrame

/-! Physical half-projectors in even-width Clements brickwork. The first
column is the one with two bypasses, matching the simulation convention. -/
noncomputable section
namespace PhotonicMesh.Device
open PhotonicMesh.Probe Finset Real Matrix
variable {n : ℕ}

def half (g : Grid n) (r : Fin n) : ℝ :=
  if g.2.val % 2 ≠ g.1.val % 2 ∧ g.2.val+1 < n ∧
      (r.val = g.2.val ∨ r.val = g.2.val+1) then 1/2 else 0

lemma pair_mass (g : Grid n) : ∑ r, half g r ≤ 1 := by
  by_cases h : g.2.val % 2 ≠ g.1.val % 2 ∧ g.2.val+1 < n
  · let q : Fin n := ⟨g.2.val+1,h.2⟩
    have e (r : Fin n) : half g r = (if g.2 = r then 1/2 else 0) +
        (if q = r then 1/2 else 0) := by
      unfold half
      simp only [Fin.ext_iff,q]
      split_ifs <;> norm_num1
      all_goals exfalso; omega
    simp_rw [e,sum_add_distrib]
    simp; norm_num
  · have e (r : Fin n) : half g r = 0 := by
      unfold half; split <;> first | rfl | omega
    simp [e]

lemma column_mass (hn : n % 2 = 0) (t r : Fin n) :
    (∑ p, half (t,p) r) ≤ 1/2 ∧ (t.val%2 = 1 → (∑ p, half (t,p) r) = 1/2) := by
  by_cases h : ∃ p, half (t,p) r ≠ 0
  · obtain ⟨p,hp⟩ := h
    have eq : half (t,p) r = 1/2 := by unfold half at *; split at hp <;> simp_all
    have he (q : Fin n) (_ : q ∈ univ) (hne : q ≠ p) : half (t,q) r = 0 := by
      simp only [half] at hp ⊢
      simp only [Ne,Fin.ext_iff] at hne
      split at hp <;> split <;> first | rfl | contradiction | omega
    rw [sum_eq_single_of_mem p (mem_univ _) he,eq]
    simp
  · push Not at h
    constructor
    · simp [h]
    · intro ht
      by_cases hr : r.val%2 = 0
      · have hh := h r
        simp [half,ht,hr,show r.val+1 < n by omega] at hh
      · let p : Fin n := ⟨r.val-1,by omega⟩
        have hh := h p
        simp [half,ht,p,show (r.val-1)%2 = 0 by omega,show r.val-1+1 = r.val by omega] at hh

def brickwork (hn : n % 2 = 0) (U : ℕ → Mat n)
    (unit : ∀ t, (U t)ᴴ * U t = 1) (co : ∀ t, U t * (U t)ᴴ = 1)
    (near : ∀ t (k j : Fin n), k.val+1 < j.val ∨ j.val+1 < k.val → U t k j = 0) : Mesh n where
  U := U
  unit := unit
  co := co
  near := near
  mask := half
  positive := by intros; unfold half; split <;> norm_num
  pair := by intro g r h; unfold half at h; split at h <;> tauto
  gate := pair_mass
  column := fun t r => (column_mass hn t r).1
  full := fun t ht r => (column_mass hn t r).2 ht

theorem all_kernels (hn : n % 2 = 0) (hs : 64 ≤ n) (U : ℕ → Mat n)
    (unit : ∀ t, (U t)ᴴ * U t = 1) (co : ∀ t, U t * (U t)ᴴ = 1)
    (near : ∀ t (k j : Fin n), k.val+1 < j.val ∨ j.val+1 < k.val → U t k j = 0)
    {a c b : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) :
    let m := brickwork hn U unit co near
    let R := response (G m) (removed m)
    let E := R (mix (Heat.weight (b/n)) (c^2) time height) / Heat.mass (b/n)
    let low (x : ℝ) := (n:ℝ)^3 * (radius x (testShift x))^2 / 8388608
    (low a ≤ R (gauss a time height) ∧ R (gauss a time height) ≤ (n:ℝ)^3/2) ∧
    (exp (-4) * low (c^2) / gaussianMass ≤ R (laplace c time height) ∧
      R (laplace c time height) ≤ (n:ℝ)^3/2) ∧
    (exp (-4-b^2)/2 * low (c^2) / (b⁻¹ + log n + exp (-1)) ≤ E ∧
      E ≤ (n:ℝ)^3 * (b⁻¹ + 2 + 2*(c⁻¹ + exp (-1) + 1)) /
        (2 * (exp (-1-b^2)*log n))) := by
  let F := frame (brickwork hn U unit co near)
  exact ⟨gaussian_bounds hs F ha,exponential_bounds hs F hc,thermal_bounds hs F hc hb⟩
end PhotonicMesh.Device
