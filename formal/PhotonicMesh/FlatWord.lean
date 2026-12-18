import Mathlib

/-! The exact first intensity moment for any reduced reversal word.
The moving labels, initially 0,...,n-1, exchange at each adjacent gate.
An elementary triangular intertwiner kills every zero-mass contrast. -/
namespace PhotonicMesh.Sorting
open Finset
noncomputable section
abbrev Vec := ℕ → ℂ
abbrev Labels := ℕ → ℕ
abbrev Op := ℕ × ℕ

def pre (v : Vec) (j : ℕ) := ∑ i ∈ range j, v i
def eigen (n s : ℕ) (a : Labels) (v : Vec) : Prop :=
  ∀ i < n, ((s:ℂ) - a i - 1) * v i = pre v i

def move (p : ℕ) (a : Labels) : Labels :=
  fun i => if i = p then a (p+1) else if i = p+1 then a p else a i

def update (p k : ℕ) (v : Vec) : Vec :=
  fun i => if i = p then (v p + k*v (p+1)) / (k+1 : ℂ)
    else if i = p+1 then (v (p+1) + k*v p) / (k+1 : ℂ) else v i

lemma pre_next (v : Vec) (i : ℕ) : pre v (i+1) = pre v i + v i := by
  rw [pre,pre,sum_range_succ]

lemma pre_same (p k i : ℕ) (v : Vec) (h : i ≠ p+1) : pre (update p k v) i = pre v i := by
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases he : i = p+1
    · subst i
      have hs : pre (update p k v) p = pre v p := by
        unfold pre
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_range] at hj
        simp [update,show j ≠ p by omega,show j ≠ p+1 by omega]
      rw [pre_next,pre_next _ p,hs,pre_next v,pre_next v p]
      simp only [update,↓reduceIte,show p+1 ≠ p by omega]
      field_simp; ring
    · rw [pre_next,pre_next v,ih he]
      simp [update,show i ≠ p by omega, he]

theorem exchange {n s p k : ℕ} {a : Labels} {v : Vec}
    (h : eigen n s a v) (hp : p+1 < n) (hk : a (p+1) = a p + k) :
    eigen n s (move p a) (update p k v) := by
  have hd : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have he := h p (by omega)
  have hf := h (p+1) hp
  rw [pre_next,hk,Nat.cast_add] at hf
  intro i hi
  by_cases e : i = p
  · subst i
    rw [pre_same _ _ _ _ (by omega)]
    simp only [move,update,↓reduceIte,hk,Nat.cast_add]
    field_simp
    linear_combination he + (k:ℂ)*hf
  by_cases e' : i = p+1
  · subst i
    rw [pre_next,pre_same _ _ _ _ (by omega)]
    simp only [move,update,↓reduceIte,e]
    field_simp
    linear_combination (k:ℂ)*he + hf
  rw [pre_same _ _ _ _ e']
  simp [move,update,e,e',h i hi]

def execute : List Op → Vec → Vec
  | [], v => v
  | (p,k)::gs, v => execute gs (update p k v)

inductive Wiring (n : ℕ) : Labels → List Op → Labels → Prop
  | stop (a) : Wiring n a [] a
  | gate {a b : Labels} {p k : ℕ} {gs : List Op} :
      p+1 < n → 0 < k → a (p+1) = a p + k →
      Wiring n (move p a) gs b → Wiring n a ((p,k)::gs) b

def reversed (n : ℕ) : Labels := fun i => n-1-i

theorem propagate {n s : ℕ} {a b : Labels} {gs : List Op}
    (hw : Wiring n a gs b) {v : Vec} (h : eigen n s a v) :
    eigen n s b (execute gs v) ∧ pre (execute gs v) n = pre v n := by
  induction hw generalizing v with
  | stop => exact ⟨h,rfl⟩
  | @gate a b p k gs hp _ hk _ ih =>
    rw [execute]
    obtain ⟨he,hs⟩ := ih (exchange h hp hk)
    exact ⟨he,hs.trans (pre_same _ _ _ _ (by omega))⟩

theorem vanish {n s : ℕ} {v : Vec}
    (h : eigen n s (reversed n) v) (hz : pre v n = 0) (i : ℕ) (hi : i < n) :
    v i = 0 := by
  have lo (j : ℕ) (hj : j + s ≤ n) : pre v j = 0 := by
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      have he := h j (by omega)
      rw [ih (by omega)] at he
      have hne : (s:ℂ) - reversed n j - 1 ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        rw [sub_eq_iff_eq_add] at e
        have hh : s = 1 + reversed n j := by exact_mod_cast e
        unfold reversed at hh; omega
      rw [pre_next,ih (by omega),(mul_eq_zero.mp he).resolve_left hne,add_zero]
  have up (j : ℕ) (hj : j ≤ n) (hs : n ≤ j+s) : pre v j = 0 := by
    induction hj using Nat.decreasingInduction with
    | self => exact hz
    | of_succ j hj ih =>
      have ht := ih (by omega)
      rw [pre_next,← h j hj] at ht
      have e : ((s:ℂ) - reversed n j) * v j = 0 := by linear_combination ht
      have hn : (s:ℂ) - reversed n j ≠ 0 := by
        rw [sub_ne_zero]
        intro eq
        have hh : s = reversed n j := by exact_mod_cast eq
        unfold reversed at hh; omega
      rw [← h j hj,(mul_eq_zero.mp e).resolve_left hn,mul_zero]
  have allz (j : ℕ) (hj : j ≤ n) : pre v j = 0 := by
    rcases le_total (j+s) n with h1|h1
    · exact lo j h1
    · exact up j hj h1
  have he := allz (i+1) hi
  rwa [pre_next,allz i hi.le,zero_add] at he


def contrast (s : ℕ) : Vec := fun j => if j+1 = s then -1 else if j = s then 1 else 0

lemma contrast_left (s j : ℕ) (hj : j < s) : pre (contrast s) j = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have h := mem_range.mp hi
  simp [contrast,show i+1 ≠ s by omega,show i ≠ s by omega]

lemma contrast_mid (s : ℕ) (h : s ≠ 0) : pre (contrast s) s = -1 := by
  cases s with
  | zero => contradiction
  | succ s => rw [pre_next,contrast_left _ _ (by omega)]; simp [contrast]

lemma contrast_right (s j : ℕ) (h : s ≠ 0) (hj : s+1 ≤ j) : pre (contrast s) j = 0 := by
  induction j, hj using Nat.le_induction with
  | base => rw [pre_next,contrast_mid _ h]; simp [contrast]
  | succ j hj ih => rw [pre_next,ih]; simp [contrast,show j+1 ≠ s by omega,show j ≠ s by omega]

def initial (n : ℕ) : Labels := fun j => if j < n then j else 0

theorem kill {n : ℕ} {gs : List Op} (hw : Wiring n (initial n) gs (reversed n))
    {s : ℕ} (h0 : s ≠ 0) (hs : s < n) (i : ℕ) (hi : i < n) : execute gs (contrast s) i = 0 := by
  have he : eigen n s (initial n) (contrast s) := by
    intro j hj
    rcases lt_trichotomy j s with h|h|h
    · rw [contrast_left _ _ h]
      by_cases e : j+1 = s
      · subst s; simp [initial,hj,contrast]
      · simp [contrast,e,ne_of_lt h]
    · subst j
      rw [contrast_mid _ h0]
      simp [initial,hs,contrast]
    · rw [contrast_right _ _ h0 h]
      simp [contrast,show j+1 ≠ s by omega,ne_of_gt h]
  obtain ⟨h,z⟩ := propagate hw he
  exact vanish h (z.trans (contrast_right _ _ h0 hs)) i hi

lemma submul (gs : List Op) (v w : Vec) (a : ℂ) :
    execute gs (fun j => v j - a*w j) = fun j => execute gs v j - a*execute gs w j := by
  induction gs generalizing v w with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨p,k⟩ := g
    have h : update p k (fun j => v j - a*w j) =
        fun j => update p k v j - a * update p k w j := by
      funext i
      unfold update
      split_ifs <;> ring
    simp only [execute,h,ih]

lemma pass_const (gs : List Op) (a : ℂ) :
    execute gs (fun _ => a) = fun _ => a := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨p,k⟩ := g
    have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    have e : (a+k*a)/(k+1:ℂ) = a := by field_simp; ring
    rw [execute,show update p k (fun _ => a) = fun _ => a by funext i; simp [update,e],ih]

lemma preserves_zero {n : ℕ} {a b : Labels} {gs : List Op} (hw : Wiring n a gs b)
    (v : Vec) (h : ∀ j < n, v j = 0) : ∀ i < n, execute gs v i = 0 := by
  induction hw generalizing v with
  | stop => exact h
  | @gate a b p k gs hp _ _ _ ih =>
    rw [execute]
    apply ih
    intro j hj
    simp [update,h p (by omega),h _ hp,h j hj]

theorem centered {n : ℕ} {gs : List Op} (hw : Wiring n (initial n) gs (reversed n))
    (v : Vec) (hz : pre v n = 0) (i : ℕ) (hi : i < n) : execute gs v i = 0 := by
  suffices ∀ m ≤ n, ∀ w : Vec, pre w n = 0 → (∀ j < n, m ≤ j → w j = 0) →
      execute gs w i = 0 from this n le_rfl v hz (by intros; omega)
  intro m
  induction m with
  | zero => intro _ w _ hh; exact preserves_zero hw w (fun j hj => hh j hj (by omega)) i hi
  | succ m ih =>
    intro hm w hwz ht
    by_cases h0 : m = 0
    · subst m
      have h : w 0 = 0 := by
        unfold pre at hwz
        rwa [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))
          (fun j hj hne => ht j (mem_range.mp hj) (by omega))] at hwz
      apply preserves_zero hw w _ i hi
      intro j hj
      by_cases e : j = 0
      · rwa [e]
      · exact ht j hj (by omega)
    let a := w m
    have aux : pre (fun j => w j - a*contrast m j) n = 0 := by
      rw [pre,sum_sub_distrib,← mul_sum]
      change pre w n - a * pre (contrast m) n = 0
      rw [hwz,contrast_right _ _ h0 hm]; ring
    have hz' := ih (by omega) _ aux (by
      intro j hj he
      rcases eq_or_lt_of_le he with e|e
      · subst j
        simp [contrast,a]
      · simp [contrast,show j+1 ≠ m by omega,ne_of_gt e,ht j hj e])
    simpa only [submul,kill hw h0 hm _ hi,mul_zero,sub_zero] using hz'

theorem flat {n : ℕ} {gs : List Op} (hw : Wiring n (initial n) gs (reversed n))
    (v : Vec) (i : ℕ) (hi : i < n) : execute gs v i = pre v n / n := by
  let a := pre v n / n
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : pre (fun j => v j - a*1) n = 0 := by
    rw [pre,sum_sub_distrib]
    simp [a,pre]; field_simp; ring
  have hc := centered hw _ he i hi
  rw [submul gs v (fun _ => 1) a,pass_const] at hc
  simpa only [mul_one,sub_eq_zero] using hc

end
end PhotonicMesh.Sorting
