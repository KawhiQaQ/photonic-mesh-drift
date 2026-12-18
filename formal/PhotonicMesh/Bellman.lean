import PhotonicMesh.ScreenInnovation

/-! A backward sweep on cut pairs. A state (k,a) requests exactly k further
cuts, all strictly greater than a and at most n. No invertibility is needed. -/
namespace PhotonicMesh.Screens
open Finset
noncomputable section

def bestOn (s : Finset ℕ) (f : ℕ → ℝ) :=
  if h : s.Nonempty then s.sup' h f else 0

lemma bestOn_spec {s : Finset ℕ} (h : s.Nonempty) (f : ℕ → ℝ) :
    (∃ x ∈ s, f x = bestOn s f) ∧ ∀ x ∈ s, f x ≤ bestOn s f := by
  rw [bestOn, dite_eq_left h]
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup' h f
  exact ⟨⟨x,hx,he.symm⟩,fun x hx => le_sup' f hx⟩

def suffix (J : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | a, b :: bs => J a b + suffix J b bs

def validTail (n k a : ℕ) (xs : List ℕ) :=
  xs.length = k ∧ a ≤ n ∧ (a :: xs).Pairwise (· < ·) ∧ ∀ x ∈ xs, x ≤ n

lemma valid_cons {n k a b : ℕ} {xs : List ℕ} :
    validTail n (k+1) a (b::xs) ↔ a < b ∧ validTail n k b xs := by
  unfold validTail
  simp only [List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
  constructor
  · tauto
  · rintro ⟨hab, he, hb, ⟨hbx,hx⟩,hm⟩
    exact ⟨he, hab.le.trans hb, ⟨⟨hab, fun x h => hab.trans (hbx x h)⟩,hbx,hx⟩,hb,hm⟩

lemma room {n k a : ℕ} {xs : List ℕ} (h : validTail n k a xs) : a+k ≤ n := by
  induction xs generalizing k a with
  | nil => simp [validTail] at h; omega
  | cons b bs ih =>
    cases k with
    | zero => simp [validTail] at h
    | succ k =>
      obtain ⟨hab,hb⟩ := valid_cons.mp h
      have := ih hb
      omega

def table (n : ℕ) (J : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, a => bestOn (Ioc a (n-k)) (fun b => J a b + table n J k b)

theorem table_optimal (n : ℕ) (J : ℕ → ℕ → ℝ) (k a : ℕ) (ha : a+k ≤ n) :
    (∃ xs, validTail n k a xs ∧ suffix J a xs = table n J k a) ∧
    ∀ xs, validTail n k a xs → suffix J a xs ≤ table n J k a := by
  induction k generalizing a with
  | zero =>
    refine ⟨⟨[], by simp [validTail]; omega, rfl⟩,fun xs hx => ?_⟩
    rw [List.eq_nil_of_length_eq_zero hx.1]
    exact le_rfl
  | succ k ih =>
    have ne : (Ioc a (n-k)).Nonempty := ⟨a+1,mem_Ioc.mpr (by omega)⟩
    obtain ⟨⟨b,hb,he⟩,hmax⟩ := bestOn_spec ne (fun b => J a b + table n J k b)
    have h := mem_Ioc.mp hb
    rw [table]
    constructor
    · obtain ⟨xs,hxs,hs⟩ := (ih b (by omega)).1
      exact ⟨b::xs,valid_cons.mpr ⟨h.1,hxs⟩, by rw [suffix,hs]; exact he⟩
    · rintro (_|⟨c,cs⟩) hc
      · simp [validTail] at hc
      obtain ⟨hac,hcs⟩ := valid_cons.mp hc
      have := room hcs
      exact (add_le_add_right ((ih c this).2 cs hcs) (J a c)).trans
        (hmax c (mem_Ioc.mpr (by omega)))

def bellman (n k : ℕ) (A : ℕ → ℝ) (J : ℕ → ℕ → ℝ) :=
  bestOn (range (n-k+1)) (fun a => A a + table n J k a)

/-- With k+1 full screens the computed value is attained, and it bounds
every feasible placement of the same cardinality. -/
theorem bellman_optimal (n k : ℕ) (hk : k ≤ n) (A : ℕ → ℝ) (J : ℕ → ℕ → ℝ) :
    (∃ a xs, validTail n k a xs ∧ A a + suffix J a xs = bellman n k A J) ∧
    ∀ a xs, validTail n k a xs → A a + suffix J a xs ≤ bellman n k A J := by
  have ne : (range (n-k+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨⟨b,hb,he⟩,hmax⟩ := bestOn_spec ne (fun a => A a + table n J k a)
  have := mem_range.mp hb
  obtain ⟨xs,hxs,hs⟩ := (table_optimal n J k b (by omega)).1
  refine ⟨⟨b,xs,hxs,by rw [hs]; exact he⟩,fun a ys hy => ?_⟩
  have hr := room hy
  exact (add_le_add_right ((table_optimal n J k a hr).2 ys hy) (A a)).trans
    (hmax a (mem_range.mpr (by omega)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def edgeScore (V : ℕ → Submodule ℝ E) (y : E) (a b : ℕ) :=
  ‖(innovation (V a) (V b)).starProjection y‖^2

lemma edge_sum (V : ℕ → Submodule ℝ E) (y : E) (a : ℕ) (xs : List ℕ) :
    suffix (edgeScore V y) a xs = gainsFrom V y a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => rw [suffix,gainsFrom,ih]; rfl

theorem feasible_iff (n k : ℕ) (hk : k ≤ n) (V : ℕ → Submodule ℝ E)
    (h : separates V) (y : E) (ε : ℝ) :
    (∃ a xs, validTail n k a xs ∧
      ‖y‖^2 - ‖(spanCuts V a xs).starProjection y‖^2 ≤ ε) ↔
      ‖y‖^2 - bellman n k (fun a => ‖(V a).starProjection y‖^2) (edgeScore V y) ≤ ε := by
  obtain ⟨⟨a,xs,hs,he⟩,hm⟩ := bellman_optimal n k hk
    (fun a => ‖(V a).starProjection y‖^2) (edgeScore V y)
  constructor
  · rintro ⟨b,bs,hb,hh⟩
    rw [chain_score V h y b bs hb.2.2.1, ← edge_sum] at hh
    exact le_trans (sub_le_sub_left (hm _ _ hb) _) hh
  · intro hh
    refine ⟨a,xs,hs,?_⟩
    rw [chain_score V h y a xs hs.2.2.1, ← edge_sum,he]
    exact hh

end
end PhotonicMesh.Screens
