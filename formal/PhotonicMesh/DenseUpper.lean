import PhotonicMesh.SpacingUpper
import PhotonicMesh.ExactScreens

/-! Remove q spaced odd screens from the central columns, leaving
all other odd screens in place. Only the exceptional gaps cost anything. -/
namespace PhotonicMesh.Predict
open Finset Real PhotonicMesh.Screens PhotonicMesh.Pack
noncomputable section
variable {m q t n : ℕ} {D : ℝ}

def origin (m : ℕ) := 2*(m/4)+1
def holes (m q : ℕ) := (range q).image (fun i => origin m + 4*i + 2)
def dense (m q : ℕ) := staggered m \ holes m q
def centre (m q : ℕ) := Ico (origin m) (origin m+4*q)

lemma cardinal (hq : 4*q ≤ m) : (dense m q).card = m-q := by
  have hsub : holes m q ⊆ staggered m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [in_staggered];rw [mem_range] at hi;unfold origin;omega
  rw [dense,card_sdiff_of_subset hsub,staggered,holes,card_image_of_injective,
    card_image_of_injective,card_range,card_range] <;> intro x y h <;> dsimp at h <;> omega

lemma missed (hq : 4*q ≤ m) (ht : t < 2*m) (hl : t ∉ dense m q) (hr : t+1 ∉ dense m q) :
    ∃ a ∈ dense m q, a ≤ t ∧ t+1-a ≤ 4 ∧ Ico a (t+1) ⊆ centre m q := by
  have h : t ∈ holes m q ∨ t+1 ∈ holes m q := by
    simp only [dense,mem_sdiff,in_staggered,not_and,not_not] at hl hr
    by_cases he : t%2=0
    · exact Or.inr (hr (by omega))
    exact Or.inl (hl (by omega))
  have hi : ∃ i < q, t = origin m + 4*i + 2 ∨ t+1 = origin m + 4*i + 2 := by
    rcases h with h|h <;> obtain ⟨i,hi,he⟩ := mem_image.mp h <;>
      exact ⟨i,mem_range.mp hi,by omega⟩
  obtain ⟨i,hi,he⟩ := hi
  refine ⟨origin m + 4*i,mem_sdiff.mpr ⟨(in_staggered ..).mpr ?_,?_⟩,by omega,by omega,?_⟩
  · unfold origin;omega
  · intro hh
    obtain ⟨j,_,hj⟩ := mem_image.mp hh
    omega
  intro x hx
  rw [mem_Ico] at hx
  exact mem_Ico.mpr (by omega)

def cap (m : ℕ) (D : ℝ) : ℝ := 6*log 5 + 96*D*(72+8*A (2*m) 4)
def price (m q : ℕ) (D : ℝ) (t : ℕ) := if t ∈ centre m q then cap m D else 0

lemma price_pos (m q t : ℕ) (hd : 0 ≤ D) : 0 ≤ price m q D t := by
  have := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  have hh := A_pos (n:=2*m) (by decide : 0 < 4)
  unfold price cap
  split <;> positivity

lemma interior (hq : 4*q ≤ m) (hd : 0 ≤ D) (ht : t ∈ centre m q) :
    tariff (2*m) 4 t D ≤ price m q D t := by
  simp only [centre,mem_Ico,origin] at ht
  have hc (s : ℕ) (hs : 2*m ≤ 8*(4+s+1)) : (↑(2*m:ℕ):ℝ)*inv 4 s ≤ 8 := by
    have hb : (↑(2*m:ℕ):ℝ) ≤ 8*(↑(4:ℕ)+(s:ℝ)+1) := by exact_mod_cast hs
    unfold inv
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact hb
  have hp : (↑(2*m:ℕ):ℝ)*side (2*m) 4 t ≤ 16 := by
    unfold side
    linarith [hc t (by omega),hc (2*m-1-t) (by omega)]
  have he : t ∈ centre m q := mem_Ico.mpr ht
  rw [price,ite_eq_left he]
  unfold tariff cap bill
  norm_num at hp ⊢
  linarith [mul_le_mul_of_nonneg_left hp hd]

lemma price_total (m q : ℕ) (hd : 0 ≤ D) :
    ∑ t ∈ Ico 0 (2*m), price m q D t ≤ 4*q*cap m D := by
  unfold price
  rw [← sum_filter]
  have he : ∑ _t ∈ centre m q, cap m D = 4*q*cap m D := by
    rw [sum_const,centre,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul];push_cast;rfl
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2)
  intro i hi _
  simpa [price,hi] using price_pos m q i hd

variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H}

theorem dense_upper (h : separates V) (hf : ∀ i, f i ∈ V i) (he : ∀ i < 2*m, f i ∈ V (i+1))
    (hq : 4*q ≤ m) (hd : 0 ≤ D)
    (views : ∀ a ∈ dense m q, ∀ b, a < b → b ≤ 2*m → b-a ≤ 4 → Decoder H E Ω V f (2*m) a b a D) :
    (dense m q).card = m-q ∧
    ∃ g, (∀ t, g t ∈ V t) ∧ ‖global (2*m) f g (dense m q)‖^2 ≤ 4*q*cap m D := by
  have hs : ∀ j, 0 < j → j ≤ 2*m → ∃ i, 0 ≤ i ∧ i < j ∧ step V f (dense m q) (price m q D) i j := by
    rintro (_|t) hj hn
    · omega
    have hfree (hy : served V (dense m q) (f t)) : step V f (dense m q) (price m q D) t (t+1) := by
      apply free _ (fun i _ => price_pos m q i hd)
      simpa [crop] using hy
    by_cases hl : t ∈ dense m q
    · exact ⟨t,Nat.zero_le _,lt_add_one _,hfree (single hl (hf t))⟩
    by_cases hr : t+1 ∈ dense m q
    · exact ⟨t,Nat.zero_le _,lt_add_one _,hfree (single hr (he t hn))⟩
    obtain ⟨a,ha,hat,hs,hi⟩ := missed hq hn hl hr
    let dec := views a ha (t+1) (by omega) hn hs
    refine ⟨a,Nat.zero_le _,by omega,forward h hf ha (by omega) dec.available ?_⟩
    exact (decoder_cost dec hd (by decide : 0 < 4) hs).trans
      (sum_le_sum fun _ ht => interior hq hd (hi ht))
  obtain ⟨z,⟨g,hg,hz⟩,_,hu⟩ := chain hs (Nat.zero_le _)
  refine ⟨cardinal hq,g,hg,?_⟩
  rw [global,← hz,← Nat.Ico_zero_eq_range]
  exact hu.trans (price_total m q hd)

end
end PhotonicMesh.Predict
