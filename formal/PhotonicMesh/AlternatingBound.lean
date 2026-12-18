import PhotonicMesh.BoundaryTransport

/-! Uniform alternating external phases, in the reflection-even/odd basis.
The even part is the missing-wall process. The odd part is propagated through
every gate of the physical pyramid, with a signed half increment on its outputs. -/
namespace PhotonicMesh.Alternating
noncomputable section
open Finset

structure State where
  odd : ℕ → ℝ
  even : ℕ → ℝ
  energy : ℝ

def start : State := ⟨fun _ => 0, fun _ => 0, 0⟩

def gate (s : State) (i j : ℕ) (k : ℝ) : State :=
  let x := (s.odd i + k * s.even j) / (1+k)
  let y := (k * s.odd i + s.even j) / (1+k)
  ⟨Function.update s.odd i (x+1/2), Function.update s.even j (y-1/2),
    s.energy + 1/2 + (x-y)⟩

def sumSq (m : ℕ) (a : ℕ → ℝ) (z : ℝ) := ∑ i ∈ range m, (a i - z)^2

def high (m : ℕ) (s : State) :=
  s.energy + sumSq m s.odd (1/2) + sumSq m s.even (-1/2)

def low (m : ℕ) (s : State) :=
  s.energy - sumSq m s.odd 0 - sumSq m s.even 0

lemma updateSq {m i : ℕ} (hi : i < m) (a : ℕ → ℝ) (x z : ℝ) :
    sumSq m (Function.update a i x) z =
    sumSq m a z + (x-z)^2 - (a i-z)^2 := by
  unfold sumSq
  rw [← add_sum_erase _ _ (mem_range.mpr hi), ← add_sum_erase (range m)
      (fun j => (a j-z)^2) (mem_range.mpr hi), Function.update_self]
  have he : ∑ j ∈ (range m).erase i, (Function.update a i x j - z)^2 =
      ∑ j ∈ (range m).erase i, (a j - z)^2 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

/-- Two exact energy balances, including the nonnegative slack. -/
theorem gate_balance (s : State) {m i j : ℕ} (hi : i < m) (hj : j < m) {k : ℝ} (hk : 0 < k) :
    let d := s.odd i - s.even j
    high m (gate s i j k) + (2*k*d - (k+1))^2 / (2*k*(1+k)^2) =
      high m s + 1/(2*k) ∧
    low m (gate s i j k) = low m s + 2*k*d^2/(1+k)^2 := by
  unfold high low gate
  dsimp only
  rw [updateSq hi, updateSq hj, updateSq hi, updateSq hj]
  constructor <;> field_simp <;> ring

def sweep (step : ℕ → State → State) (s : State) : ℕ → State
  | 0 => s
  | i+1 => step i (sweep step s i)

lemma sweep_le {n : ℕ} (s : State) (step : ℕ → State → State)
    (V : State → ℝ) (cost : ℕ → ℝ)
    (h : ∀ i < n, ∀ u, V (step i u) ≤ V u + cost i) :
    V (sweep step s n) ≤ V s + ∑ i ∈ range n, cost i := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep, sum_range_succ, ← add_assoc]
    exact (h n (by omega) _).trans (add_le_add (ih (fun i hi => h i (by omega))) le_rfl)

def cell (m c p : ℕ) (s : State) : State :=
  if p+1 < 2*m ∧ (c+p)%2 = 1 then
    gate s (p/2) ((p+1)/2) (clementsK (2*m) p c)
  else s

def oddSweep (m : ℕ) : State :=
  sweep (fun c s => sweep (cell m c) s (2*m)) start (2*m)

def reciprocal (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
def sides (n i : ℕ) := reciprocal i + reciprocal (n-1-i)

lemma cell_ineq {m c p : ℕ} (_hc : c < 2*m) (s : State) :
    high m (cell m c p s) ≤ high m s + (sides (2*m) p + sides (2*m) c) ∧
    low m s ≤ low m (cell m c p s) := by
  have hr (x : ℕ) : 0 < reciprocal x := by unfold reciprocal; positivity
  unfold cell
  split
  next hp =>
    let k := clementsK (2*m) p c
    have hk : 0 < k := by unfold k clementsK; omega
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    have bal := gate_balance s (m:=m) (i:=p/2) (j:=(p+1)/2) (by omega) (by omega) hkr
    have hu : 1/(2*(k:ℝ)) ≤ sides (2*m) p + sides (2*m) c := by
      have hh (x : ℕ) (hx : x+1 ≤ 2*k) : 1/(2*(k:ℝ)) ≤ reciprocal x := by
        unfold reciprocal
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)
      have ht : p+1 ≤ 2*k ∨ 2*m-1-p+1 ≤ 2*k ∨ c+1 ≤ 2*k ∨ 2*m-1-c+1 ≤ 2*k := by
        unfold k clementsK
        omega
      unfold sides
      rcases ht with h|h|h|h <;> linarith [hh _ h, hr p, hr (2*m-1-p), hr c, hr (2*m-1-c)]
    constructor
    · exact (le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) bal.1).trans
        (by gcongr)
    · rw [bal.2]; exact le_add_of_nonneg_right (by positivity)
  · unfold sides
    constructor
    · linarith [hr p, hr (2*m-1-p), hr c, hr (2*m-1-c)]
    · exact le_rfl

lemma side_sum (n : ℕ) : ∑ i ∈ range n, sides n i = 2 * (harmonic n : ℝ) := by
  unfold sides
  rw [sum_add_distrib, sum_range_reflect, ← two_mul]
  simp [harmonic, reciprocal]

theorem oddSweep_bound (m : ℕ) :
    0 ≤ (oddSweep m).energy ∧
    (oddSweep m).energy ≤ (m:ℝ)/2 + 4*(2*(m:ℝ))*(harmonic (2*m) : ℝ) := by
  let n := 2*m
  let step := fun c s => sweep (cell m c) s n
  have ht : high m (oddSweep m) ≤ high m start +
      ∑ c ∈ range n, ∑ p ∈ range n, (sides n p + sides n c) := by
    apply sweep_le start step (high m)
    intro c hc s
    apply sweep_le
    exact fun p _ u => (cell_ineq (p:=p) hc u).1
  have hb : -low m (oddSweep m) ≤ -low m start + ∑ _c ∈ range n, (0:ℝ) := by
    apply sweep_le start step (fun s => -low m s)
    intro c hc s
    have hh := sweep_le (n:=n) s (cell m c) (fun u => -low m u) (fun _ => 0)
      (fun p _ u => by simpa using neg_le_neg (cell_ineq (p:=p) hc u).2)
    simpa [step] using hh
  have sumId : (∑ c ∈ range n, ∑ p ∈ range n, (sides n p + sides n c)) =
      4*(n:ℝ)*(harmonic n : ℝ) := by
    simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, side_sum]
    ring
  rw [sumId] at ht
  have hi : high m start = (m:ℝ)/2 := by simp [high, start, sumSq]; ring
  rw [hi] at ht
  have hlo : low m start = 0 := by simp [low, start, sumSq]
  rw [hlo] at hb
  simp only [sum_const_zero, add_zero, neg_le_neg_iff] at hb
  have nonneg (v : ℕ → ℝ) (z : ℝ) : 0 ≤ sumSq m v z := by unfold sumSq; positivity
  constructor
  · unfold low at hb
    linarith [nonneg (oddSweep m).odd 0, nonneg (oddSweep m).even 0]
  · change high m (oddSweep m) ≤ (m:ℝ)/2 + 4*((2*m:ℕ):ℝ)*(harmonic (2*m) : ℝ) at ht
    rw [Nat.cast_mul, Nat.cast_ofNat] at ht
    unfold high at ht
    linarith [nonneg (oddSweep m).odd (1/2), nonneg (oddSweep m).even (-1/2)]


lemma odd_bounds (m : ℕ) :
    (harmonic m : ℝ)/2 ≤ (oddHarm m : ℝ) ∧ (oddHarm m : ℝ) ≤ (harmonic m : ℝ) := by
  induction m with
  | zero => simp [oddHarm]
  | succ m ih =>
    rw [harmonic_succ, oddHarm_succ]
    push_cast
    have h1 : 1/(2*(m:ℝ)+1) ≤ ((m:ℝ)+1)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    have h2 : ((m:ℝ)+1)⁻¹/2 ≤ 1/(2*(m:ℝ)+1) := by
      rw [← one_div, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    constructor <;> linarith [ih.1, ih.2]

/-- Reflection symmetry kills the cross term between the centered wall
and the odd dipole. This version works for weighted paths in any finite ensemble. -/
theorem reflection_split {ι : Type*} [Fintype ι] (mirror : Equiv.Perm ι)
    (w e o : ι → ℝ) (hw : ∀ i, w (mirror i) = w i)
    (he : ∀ i, e (mirror i) = e i) (ho : ∀ i, o (mirror i) = -o i) :
    ∑ i, w i * (e i + o i)^2 = (∑ i, w i * (e i)^2) + ∑ i, w i * (o i)^2 := by
  have h := Equiv.sum_comp mirror (fun i => w i * (e i + o i)^2)
  simp only [hw, he, ho] at h
  have hh : (∑ i, w i * (e i + o i)^2) + (∑ i, w i * (e i + -o i)^2) =
      2 * ((∑ i, w i * (e i)^2) + ∑ i, w i * (o i)^2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  linarith

def phiEnergy (m : ℕ) : ℝ := (wallEnergy m : ℝ) + (oddSweep m).energy

theorem sandwich (m : ℕ) :
    (wallEnergy m : ℝ) ≤ phiEnergy m ∧
    phiEnergy m ≤ (wallEnergy m : ℝ) + (m:ℝ)/2 + 8*m*(harmonic (2*m) : ℝ) := by
  unfold phiEnergy
  constructor <;> linarith [(oddSweep_bound m).1, (oddSweep_bound m).2]

/-- Explicit two-sided logarithmic bounds in half-width m. -/
theorem alternating_log_bounds (m : ℕ) (hm : 1 ≤ m) (hl : 6 ≤ Real.log ((m:ℝ)+1)) :
    m * Real.log ((m:ℝ)+1) / 4 ≤ phiEnergy m ∧
    phiEnergy m ≤ 16*m * Real.log ((m:ℝ)+1) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have logLower := log_add_one_le_harmonic m
  push_cast at logLower
  have logUpper := harmonic_le_one_add_log m
  have logUpper2 := harmonic_le_one_add_log (2*m)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num)
    (show (m:ℝ) ≠ 0 by linarith)] at logUpper2
  have hmLog := Real.log_le_log (show 0 < (m:ℝ) by linarith) (show (m:ℝ) ≤ m+1 by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have lo : Real.log ((m:ℝ)+1)/2 ≤ (oddHarm m : ℝ) := by linarith [(odd_bounds m).1]
  have up : (oddHarm m : ℝ) ≤ 1 + Real.log ((m:ℝ)+1) := by linarith [(odd_bounds m).2]
  have hi : (harmonic (2*m) : ℝ) ≤ 2 + Real.log ((m:ℝ)+1) := by linarith
  obtain ⟨hlo, hhi⟩ := sandwich m
  rw [wallEnergy_closed] at hlo hhi
  push_cast at hlo hhi
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ m+1/2 by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left up (show (0:ℝ) ≤ m+1/2 by positivity),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m)]

end
end PhotonicMesh.Alternating
