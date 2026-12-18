import PhotonicMesh.ScreenSchedule

/-! Every layout with bounded gaps, including the two exterior gaps.
Use one right endpoint for the prefix and left endpoints thereafter. -/
namespace PhotonicMesh.Predict
open Finset Real PhotonicMesh.Screens PhotonicMesh.Pack
noncomputable section
variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {a b l n d t k : ℕ} {S : Finset ℕ} {D : ℝ}

structure Decoder (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (V : ℕ → Submodule ℝ H) (f : ℕ → H) (n a b t : ℕ) (D : ℝ) where
  view : Coupling E Ω n a b D
  see : H →ₗ[ℝ] (Ω → E)
  iso : ∀ z, ‖z‖^2 = Bridge.avg view.μ (fun x => ‖see z x‖^2)
  cmd : H
  available : cmd ∈ V t
  model : ∀ x, see (crop f a b - cmd) x = (1/2:ℝ) • ((∑ j,view.G x j)-view.M x)

omit [FiniteDimensional ℝ H] in
lemma decoder_cost (v : Decoder H E Ω V f n a b t D) (hD : 0 ≤ D) (hd : 0 < d)
    (hs : b-a ≤ d) : ‖crop f a b-v.cmd‖^2 ≤ ∑ j ∈ Ico a b, tariff n d j D := by
  rw [v.iso]
  simp only [v.model]
  exact gap v.view hD hd hs

def spacing (S : Finset ℕ) (n l d : ℕ) :=
  l ∈ S ∧ l ≤ n ∧ l ≤ d ∧ ∀ b, l < b → b ≤ n → ∃ a ∈ S, l ≤ a ∧ a < b ∧ b-a ≤ d

theorem spacing_upper (h : separates V) (hf : ∀ i, f i ∈ V i)
    (hs : spacing S n l d) (hD : 0 ≤ D) (hd : 0 < d)
    (front : Decoder H E Ω V f n 0 l l D)
    (views : ∀ a ∈ S, ∀ b, a < b → b ≤ n → b-a ≤ d → Decoder H E Ω V f n a b a D) :
    ∃ g, (∀ t, g t ∈ V t) ∧ ‖global n f g S‖^2 ≤
      2*(6*n*log (d+1) + 6*D*(d:ℝ)^2*n*(8+16*A n d)) := by
  obtain ⟨hl,hln,hld,hstep⟩ := hs
  have hchain : ∀ b, l < b → b ≤ n → ∃ a, l ≤ a ∧ a < b ∧ step V f S (fun j =>
      tariff n d j D) a b := by
    intro b h1 h2
    obtain ⟨a,ha,hla,hab,hh⟩ := hstep b h1 h2
    let dec := views a ha b hab h2 hh
    exact ⟨a,hla,hab,forward h hf ha hab.le dec.available (decoder_cost dec hD hd hh)⟩
  obtain ⟨z,hz,_,hc⟩ := chain hchain hln
  obtain ⟨g,hg,he⟩ := join (single hl front.available) hz
  refine ⟨g,hg,?_⟩
  have eq : global n f g S = (crop f 0 l-front.cmd) + (crop f l n-z) := by
    unfold global
    rw [← he,← Nat.Ico_zero_eq_range]
    change crop f 0 n - _ = _
    rw [paste f (Nat.zero_le l) hln]
    abel
  have hh := decoder_cost front hD hd (by omega : l-0 ≤ d)
  have hsum := add_le_add hh hc
  rw [sum_Ico_consecutive _ (Nat.zero_le l) hln,Nat.Ico_zero_eq_range] at hsum
  have ht := hsum.trans (total_rate n d hD hd)
  rw [eq]
  have aux (x y : H) : ‖x+y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]
  exact (aux _ _).trans (by linarith)

def centres (k : ℕ) (c : ℕ → ℕ) := (range k).image c

lemma rounded {c : ℕ → ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    (low : ∀ i < k, 2*k*c i ≤ (2*i+1)*n+k)
    (high : ∀ i < k, (2*i+1)*n ≤ 2*k*c i+k) :
    (centres k c).card = k ∧ spacing (centres k c) n (c 0) (n/k+1) := by
  have hdiv := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (n/k))
  have mono (i j : ℕ) (hi : i < j) (hj : j < k) : c i ≤ c j := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left (2*k) h
    have h2 := Nat.mul_le_mul_right n hi
    rw [Nat.succ_eq_add_one] at h1 h2
    nlinarith [low j hj,high i (hi.trans hj),low i (hi.trans hj),high j hj]
  have hfirst : c 0 ≤ n := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*k) h
    rw [Nat.succ_eq_add_one] at hh
    nlinarith [low 0 hk]
  have hstep (i : ℕ) (hi : i+1 < k) : c (i+1) ≤ c i+(n/k+1) := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*k) h
    rw [Nat.succ_eq_add_one] at hh
    nlinarith [low (i+1) hi,high i (by omega)]
  have hfinal : n ≤ c (k-1) + (n/k+1) := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*k) h
    rw [Nat.succ_eq_add_one] at hh
    have hx := high (k-1) (by omega)
    have he : k-1+1=k := by omega
    nlinarith [congrArg (· * n) he]
  have hinj (i j : ℕ) (hi : i < j) (hj : j < k) : c i < c j := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2*k) h
    have hh' := Nat.mul_le_mul_right n hi
    rw [Nat.succ_eq_add_one] at hh'
    nlinarith [low i (by omega),high j hj]
  constructor
  · rw [centres,card_image_of_injOn,card_range]
    intro i hi j hj he
    rw [mem_coe,mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hinj i j h hj).ne he)
    · exact h
    · exact False.elim ((hinj j i h hi).ne he.symm)
  refine ⟨mem_image_of_mem _ (mem_range.mpr hk),hfirst,?_,?_⟩
  · by_contra! h
    have hh := Nat.mul_le_mul_left (2*k) h
    rw [Nat.succ_eq_add_one] at hh
    nlinarith [low 0 hk]
  intro b hl hb
  let T := (range k).filter (fun i => c i < b)
  have hne : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hk,hl⟩⟩
  let i := T.max' hne
  obtain ⟨hi,hib⟩ := mem_filter.mp (T.max'_mem hne)
  rw [mem_range] at hi
  change c i < b at hib
  change i < k at hi
  refine ⟨c i,mem_image_of_mem _ (mem_range.mpr hi),?_,hib,?_⟩
  · rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [h]
    exact mono 0 i h hi
  by_cases h : i+1 < k
  · have hge : b ≤ c (i+1) := by
      by_contra! he
      exact (Nat.lt_succ_self i).not_ge (le_max' T _ (mem_filter.mpr ⟨mem_range.mpr h,he⟩))
    have := hstep i h
    omega
  rw [show i = k-1 by omega, Nat.sub_le_iff_le_add,add_comm (n/k+1)]
  exact hb.trans hfinal

end
end PhotonicMesh.Predict
