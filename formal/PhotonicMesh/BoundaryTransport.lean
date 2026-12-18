import PhotonicMesh.ClementsExact

/-! Resolve the boundary propagator in physical column order.  Distance is
measured inward from the chosen wall.  Time zero is just after defect 2a. -/
namespace PhotonicMesh

def wallK (m a : ℕ) (bottom : Bool) (t p : ℕ) : ℚ :=
  clementsK (2*m) (if bottom then 2*m-2-p else p) (2*a+1+t)

def wallRay (m a : ℕ) (bottom : Bool) : ℕ → ℕ → ℚ
  | 0, i => if i = 0 then 1 else 0
  | t+1, i =>
    let p := if (t+i)%2 = 0 then i else i-1
    if (i = 0 ∧ t%2 = 1) ∨ p+1 ≥ 2*m then wallRay m a bottom t i
    else applyGate (wallK m a bottom t p) p (wallRay m a bottom t) i

theorem wallRay_outside (m a : ℕ) (b : Bool) (t i : ℕ) (h : t < i) :
    wallRay m a b t i = 0 := by
  induction t generalizing i with
  | zero => simp [wallRay, show i ≠ 0 by omega]
  | succ t ih =>
    rw [wallRay]
    have hi := ih i (by omega)
    have h₁ := ih (i-1) (by omega)
    have h₂ := ih (i+1) (by omega)
    by_cases he : (t+i)%2 = 0
    · simp [he, applyGate, hi, h₂]
    · simp [he, applyGate, hi, h₁, Nat.sub_add_cancel (show 1 ≤ i by omega)]

private theorem wall_pair {m a r p : ℕ} (b : Bool) (hr : a+r+1 < m) (hp : p ≤ r) :
    let t := 2*r-p
    let z := applyGate (2*((p:ℚ)+1)) p (wallRay m a b t)
    wallRay m a b (t+1) p = z p ∧ wallRay m a b (t+1) (p+1) = z (p+1) := by
  have hk : wallK m a b (2*r-p) p = 2*((p:ℚ)+1) := by
    unfold wallK
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clementsK_in_causal_diamond (a:=a) (b:=a+r+1) hr (by omega)
        (by omega) (by omega) (by omega)]
      push_cast
      rfl
    · simp only [↓reduceIte]
      rw [clementsK_in_bottom_causal_diamond (a:=a) (b:=a+r+1) hr (by omega)
        (by omega) (by omega) (by omega)]
      push_cast
      rfl
  dsimp only
  constructor
  · rw [wallRay]
    rw [ite_eq_left (show (2*r-p+p)%2 = 0 by omega), ite_eq_right (by omega), hk]
  · rw [wallRay]
    rw [ite_eq_right (show ¬ (2*r-p+(p+1))%2 = 0 by omega), Nat.add_sub_cancel,
      ite_eq_right (by omega), hk]

private lemma sweep_above (p j : ℕ) (v : ℕ → ℚ) (h : p+1 < j) :
    sweepDown 2 p v j = v j := by
  induction p generalizing v with
  | zero => simp [sweepDown, applyGate, show j ≠ 0 by omega, show j ≠ 1 by omega]
  | succ p ih =>
    rw [sweepDown, ih _ (by omega)]
    simp [applyGate, show j ≠ p+1 by omega, show j ≠ p+1+1 by omega]

private lemma wall_diagonal {m a r : ℕ} (b : Bool) (hr : a+r+1 < m)
    (p : ℕ) (hp : p ≤ r) (v : ℕ → ℚ)
    (hv : ∀ i ≤ p, v i = wallRay m a b (2*r-i) i)
    (hc : v (p+1) = wallRay m a b (2*r-p) (p+1)) :
    ∀ j ≤ p+1, sweepDown 2 p v j = wallRay m a b (2*r+2-j) j := by
  induction p generalizing v with
  | zero =>
    have H := wall_pair (p:=0) b hr hp
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at H hc
    have hv0 := hv 0 le_rfl
    simp only [Nat.sub_zero] at hv0
    intro j hj
    interval_cases j
    · rw [sweepDown, Nat.sub_zero, wallRay]
      rw [ite_eq_left (Or.inl ⟨rfl, by omega⟩), H.1]
      simp [applyGate, hv0, hc]
    · rw [sweepDown, show 2*r+2-1 = 2*r+1 by omega, H.2]
      simp [applyGate, hv0, hc]
  | succ p ih =>
    let w := applyGate (2 * ((p : ℚ) + 2)) (p+1) v
    have H := wall_pair (p:=p+1) b hr hp
    have hw1 : w (p+1) = wallRay m a b (2*r-p) (p+1) := by
      rw [show 2*r-p = 2*r-(p+1)+1 by omega, H.1]
      simp [w, applyGate, hv (p+1) le_rfl, hc, add_assoc]
      ring
    have hw2 : w (p+1+1) = wallRay m a b (2*r+2-(p+1+1)) (p+1+1) := by
      rw [show 2*r+2-(p+1+1) = 2*r-(p+1)+1 by omega, H.2]
      simp [w, applyGate, hv (p+1) le_rfl, hc, add_assoc]
      ring
    have hw : ∀ i ≤ p, w i = wallRay m a b (2*r-i) i := by
      intro i hi
      simp [w, applyGate, show i ≠ p+1 by omega, show i ≠ p+1+1 by omega, hv i (by omega)]
    intro j hj
    rw [sweepDown]
    change sweepDown 2 p w j = _
    by_cases h : j ≤ p+1
    · exact ih (by omega) w hw hw1 j h
    · rw [sweep_above _ _ _ (by omega), show j = p+1+1 by omega, hw2]

theorem wallRay_sweep {m a : ℕ} (b : Bool) (r : ℕ) (hr : a+r < m) :
    ∀ j ≤ r, diamondState 2 r j = wallRay m a b (2*r-j) j := by
  induction r with
  | zero => intro j hj; simp [diamondState, wallRay]
  | succ r ih =>
    have hc : diamondState 2 r (r+1) = wallRay m a b (2*r-r) (r+1) := by
      rw [wallRay_outside _ _ _ _ _ (by omega), diamondState_eq_exact (by norm_num)]
      simp [exactDiamond]
    rw [diamondState, Nat.mul_succ]
    exact wall_diagonal b hr r le_rfl _ (ih (by omega)) hc

theorem wall_return {m a d : ℕ} (b : Bool) (h : a+d < m) :
    wallRay m a b (2*d) 0 = 1 / (2*(d:ℚ)+1) := by
  simpa using (wallRay_sweep b d h 0 (by omega)).symm.trans (clements_diamond_return d)

/-- Both same-wall returns and both opposite-wall transitions with the 1/2
amplitude of the two missing common-mode pairs. -/
def wallGram (m i j : ℕ) : ℚ :=
  let a := min i j
  let d := max i j - a
  (wallRay m a false (2*d) 0 + wallRay m a true (2*d) 0 +
   wallRay m a false (2*d) (2*m-1) + wallRay m a true (2*d) (2*m-1)) / 4

theorem wallGram_eq {m i j : ℕ} (hi : i < m) (hj : j < m) :
    wallGram m i j = clementsDefectGram i j := by
  unfold wallGram
  dsimp only
  rw [wall_return false (by omega), wall_return true (by omega),
    wallRay_outside _ _ _ _ _ (by omega), wallRay_outside _ _ _ _ _ (by omega),
    clementsDefectGram_eq]
  rw [show (if i ≤ j then j-i else i-j) = max i j - min i j by split <;> omega]
  have h : 0 ≤ ((max i j - min i j : ℕ) : ℚ) := by positivity
  field_simp
  ring

def wallEnergy (m : ℕ) : ℚ :=
  (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, wallGram m i j) - (m:ℚ)/2

theorem wallEnergy_closed (m : ℕ) :
    wallEnergy m = ((m:ℚ)+1/2)*oddHarm m - 3*(m:ℚ)/2 := by
  rw [← clements_Epi_closed_form]
  unfold wallEnergy
  congr 1
  exact Finset.sum_congr rfl fun _ hi => Finset.sum_congr rfl fun _ hj =>
    wallGram_eq (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

end PhotonicMesh
