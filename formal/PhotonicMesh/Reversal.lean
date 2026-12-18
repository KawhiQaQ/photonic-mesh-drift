import PhotonicMesh.Twirl
import PhotonicMesh.ClementsExact

/-! An all-width certificate for the geometric rectangular word. At a wall a
moving label pauses for a step. The crossing gap is the Russell weight. -/
namespace PhotonicMesh.Sorting

theorem join {n : ℕ} {a b c : Labels} {gs hs : List Op}
    (h : Wiring n a gs b) (g : Wiring n b hs c) : Wiring n a (gs++hs) c := by
  induction h with
  | stop => exact g
  | gate hp hk he _ ih => exact Wiring.gate hp hk he (ih g)

def beam (n t : ℕ) : Labels := fun i =>
  if i < n then
    if (i+t)%2 = 1 then max (i-t) (t-1-i)
    else min (i+t) (2*n-1-i-t)
  else 0

def stage (n t p : ℕ) : Labels := fun i =>
  if i < p ∨ (i = p ∧ (i+t)%2 = 0) then beam n (t+1) i else beam n t i

lemma boundary (n t : ℕ) (ht : t < n) :
    stage n t 0 = beam n t ∧ stage n t n = beam n (t+1) := by
  constructor <;> funext i <;> unfold stage beam <;> split_ifs <;> omega

lemma crossing {n t p : ℕ} (ht : t < n) (hp : p+1 < n) (ha : (p+t)%2 = 1) :
    0 < clementsK n p t ∧
    stage n t p (p+1) = stage n t p p + clementsK n p t ∧
    move p (stage n t p) = stage n t (p+1) := by
  constructor
  · unfold clementsK; omega
  constructor
  · unfold stage beam clementsK; split_ifs <;> omega
  · funext i
    by_cases e : i = p
    · subst i; unfold move stage beam; split_ifs <;> omega
    by_cases e' : i = p+1
    · subst i; unfold move stage beam; split_ifs <;> omega
    unfold move stage; split_ifs <;> first | rfl | omega

lemma bypass {n t p : ℕ} (ht : t < n) (h : ¬(p+1 < n ∧ (p+t)%2 = 1)) :
    stage n t p = stage n t (p+1) := by
  funext i
  unfold stage
  split_ifs <;> first | rfl | (unfold beam; split_ifs <;> omega)

def column (n t : ℕ) : ℕ → List Op
  | 0 => []
  | p+1 => if p+1 < n ∧ (p+t)%2 = 1 then column n t p ++ [(p,clementsK n p t)]
    else column n t p

theorem column_wiring (n t : ℕ) (ht : t < n) (p : ℕ) :
    Wiring n (beam n t) (column n t p) (stage n t p) := by
  induction p with
  | zero => rw [column,(boundary n t ht).1]; exact Wiring.stop _
  | succ p ih =>
    rw [column]
    split
    · rename_i h
      obtain ⟨hk,hg,he⟩ := crossing ht h.1 h.2
      apply join ih
      apply Wiring.gate h.1 hk hg
      rw [he]
      exact Wiring.stop _
    · rename_i h
      rw [← bypass ht h]
      exact ih

def rectangle (n : ℕ) : ℕ → List Op
  | 0 => []
  | t+1 => rectangle n t ++ column n t n

theorem rectangle_wiring (n : ℕ) : Wiring n (initial n) (rectangle n n) (reversed n) := by
  have allCols (t : ℕ) (ht : t ≤ n) : Wiring n (initial n) (rectangle n t) (beam n t) := by
    induction t with
    | zero =>
      rw [rectangle,show beam n 0 = initial n by
        funext i; unfold beam initial; split_ifs <;> omega]
      exact Wiring.stop _
    | succ t ih =>
      rw [rectangle]
      apply join (ih (by omega))
      rw [← (boundary n t ht).2]
      exact column_wiring n t ht n
  rw [show reversed n = beam n n by funext i; unfold reversed beam; split_ifs <;> omega]
  exact allCols n le_rfl

theorem rectangle_flat (n : ℕ) (v : Vec) (i : ℕ) (hi : i < n) :
    execute (rectangle n n) v i = pre v n / n := flat (rectangle_wiring n) v i hi

def bank (n s : ℕ) : Labels :=
  fun i => if s+i < n then s+i else n-1-i

def rowState (n s p : ℕ) : Labels :=
  fun i => if i < p then s+i+1 else if i = p then s else bank n s i

def diagonal : ℕ → List Op
  | 0 => []
  | p+1 => diagonal p ++ [(p,p+1)]

theorem diagonal_wiring (n s p : ℕ) (hp : s+p < n) :
    Wiring n (bank n s) (diagonal p) (rowState n s p) := by
  induction p with
  | zero =>
    rw [diagonal,show rowState n s 0 = bank n s by
      funext i; unfold rowState bank; split_ifs <;> omega]
    exact Wiring.stop _
  | succ p ih =>
    rw [diagonal]
    apply join (ih (by omega))
    apply Wiring.gate (by omega) (by omega)
    · unfold rowState bank; split_ifs <;> omega
    · rw [show move p (rowState n s p) = rowState n s (p+1) by
        funext i; unfold move rowState bank; split_ifs <;> omega]
      exact Wiring.stop _

def triangle (n : ℕ) : ℕ → List Op
  | 0 => []
  | s+1 => triangle n s ++ diagonal (n-1-s)

theorem triangle_wiring (n : ℕ) : Wiring n (initial n) (triangle n n) (reversed n) := by
  have rows (s : ℕ) (hs : s ≤ n) : Wiring n (initial n) (triangle n s) (bank n s) := by
    induction s with
    | zero =>
      rw [triangle,show bank n 0 = initial n by
        funext i; unfold bank initial;split_ifs <;> omega]
      exact Wiring.stop _
    | succ s ih =>
      rw [triangle]
      apply join (ih (by omega))
      rw [show bank n (s+1) = rowState n s (n-1-s) by
        funext i; unfold rowState bank;split_ifs <;> omega]
      exact diagonal_wiring n s _ (by omega)
  rw [show reversed n = bank n n by funext i; unfold reversed bank; split_ifs <;> omega]
  exact rows n le_rfl

/-- Gates are enumerated in observable pullback order. The optical
operator need not have been identified with a Haar measure. -/
theorem geometric_twirl {n : ℕ} {e : Sample.Chart n} {gs : List (Sample.Gate n)}
    (ha : List.Forall₂ (Sample.aligns e) gs (rectangle (n+2) (n+2)) ∨
      List.Forall₂ (Sample.aligns e) gs (triangle (n+2) (n+2)))
    (rs : List (Sample.R n)) (hr : ∀ i, i ∈ rs) (A : Sample.M n) :
    Sample.draw (rs.foldl Sample.wash A) gs.reverse 1 =
      Matrix.diagonal (fun _ => A.trace / ((n+2:ℕ):ℂ)) := by
  rcases ha with h|h
  · exact Sample.sampler_twirl h (rectangle_wiring _) rs hr A
  · exact Sample.sampler_twirl h (triangle_wiring _) rs hr A
end PhotonicMesh.Sorting
