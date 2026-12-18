import PhotonicMesh.BudgetConnection

/-! Explicit Clements chain. No flow, moment, matrix or path-space
hypotheses appear in the final screen floor. -/
namespace PhotonicMesh.Budget
open Finset PhotonicMesh.Rays
noncomputable section
variable {m c p : ℕ}

def columnStep (m c : ℕ) (x : Rails m) (p : ℕ) :=
  if active m c p then mix (clementsK (2*m) p c) (read x p) (read x (p+1))
  else if p ≠ 0 ∧ active m c (p-1) then
    mix (clementsK (2*m) (p-1) c) (read x p) (read x (p-1))
  else read x p

lemma block_action (h : active m c p) (x : Rails m) :
    columnStep m c x p = mix (clementsK (2*m) p c) (read x p) (read x (p+1)) ∧
    columnStep m c x (p+1) = mix (clementsK (2*m) p c) (read x (p+1)) (read x p) := by
  have he : ¬active m c (p+1) := by unfold active at *; omega
  simp [columnStep,h,he]

lemma conservation (c : ℕ) (x : Rails m) :
    ∑ i : Fin (2*m), columnStep m c x i.val = ∑ i, x i := by
  rw [Fin.sum_univ_eq_sum_range (columnStep m c x),sum_fin_eq_sum_range,← sub_eq_zero,
    ← sum_sub_distrib]
  change ∑ p ∈ range (2*m), (columnStep m c x p - read x p) = 0
  rw [sum_pairs (m:=m) (c:=c) _ (fun _ => 0)]
  · simp
  · intro i hi
    rw [(block_action hi x).1,(block_action hi x).2]
    unfold mix; field_simp; ring
  · intro i _ h h'
    have h0 : ¬(i ≠ 0 ∧ active m c (i-1)) := by tauto
    simp [columnStep,h,h0]

lemma expand_step (c p : ℕ) (x : Rails m) :
    (∑ i, x i * columnStep m c (mark i) p) = columnStep m c x p := by
  have e (r : ℕ) : (∑ i, x i * read (mark i) r) = read x r := by
    by_cases hr : r < 2*m
    · simp [read,hr,mark,mul_ite]
    · simp [read,hr]
  have he (k a b : ℕ) :
      (∑ i, x i * mix k (read (mark i) a) (read (mark i) b)) = mix k (read x a) (read x b) := by
    rw [← e a,← e b]
    simp only [mix,mul_sum,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun i _ => by ring
  by_cases h : active m c p
  · simp only [columnStep,ite_eq_left h,he]
  by_cases h' : p ≠ 0 ∧ active m c (p-1)
  · simp only [columnStep,ite_eq_right h,ite_eq_left h',he]
  simp only [columnStep,ite_eq_right h,ite_eq_right h',e]

def clements (m : ℕ) : Chain (Fin (2*m)) where
  K t i j := columnStep m t (mark i) j.val
  positive := by
    intro t i j
    have hn (p : ℕ) : 0 ≤ read (mark i) p := by
      unfold read mark; split_ifs <;> norm_num
    have hp (k a b : ℕ) : 0 ≤ mix k (read (mark i) a) (read (mark i) b) :=
      div_nonneg (add_nonneg (hn _) (mul_nonneg (by positivity) (hn _))) (by positivity)
    unfold columnStep; split_ifs <;> first | exact hp _ _ _ | exact hn _
  row t i := by rw [conservation]; simp [mark]
  col t j := by
    have h := expand_step t j.val (m:=m) (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    have one (k : ℕ) : mix k 1 1 = 1 := by unfold mix; field_simp
    unfold columnStep
    split_ifs with he hf
    · simp [read,he.1,one]
    · simp [read,show j.val-1 < 2*m by omega,one]
    · simp [read]

theorem actual_columns (m : ℕ) : Columns (clements m) := by
  have act (c p : ℕ) (hp : p < 2*m) (x : Rails m) :
      read (push (clements m) c x) p = columnStep m c x p := by
    simp only [read,dite_eq_left hp,push,clements,expand_step]
  constructor
  · intro c _ p hp x
    rw [act c p (by have := hp.1;omega),act c _ hp.1]
    exact block_action hp x
  · intro c _ i hi h h' x
    have h0 : ¬(i ≠ 0 ∧ active m c (i-1)) := by tauto
    rw [act c i hi];simp [columnStep,h,h0]

theorem clements_floor {ι : Type} [Fintype ι] {S : Finset ℕ} (hm : 2 ≤ m)
    (cmd f : ι → Profile) (z : ι → ℝ)
    (absent : ∀ l c, c ∉ S → ∀ i, cmd l c i = 0)
    (unit : ∀ j < m, ∑ l, (f l (2*j) 1)^2 = 1) :
    (m:ℝ) - S.card ≤
      30 * ∑ l, loss (histories (clements m) (2*m)) (cmd l) (f l) (z l) :=
  path_floor hm (actual_columns m) _ cmd f z absent unit
end
end PhotonicMesh.Budget
