import PhotonicMesh.UniformBudget
/-! Conditional first and second moments on the physical rails. Obtain the
global dissipation formula by summing local balances, including bypasses.
A screen shifts the mean and leaves the variance unchanged. -/
namespace PhotonicMesh.Budget
open Finset
noncomputable section
variable {m c : ℕ} {S : Finset ℕ} {v cmd f J : Profile}

/-- Cancel the within-pair flux in a whole column. A missing pair has
zero cost and either bypass contributes zero increment. -/
lemma sum_pairs (w a : ℕ → ℝ)
    (pair : ∀ i, active m c i → w i + w (i+1) = a i)
    (idle : ∀ i < 2*m, ¬ active m c i → (i=0 ∨ ¬ active m c (i-1)) → w i = 0) :
    ∑ i ∈ range (2*m), w i =
    ∑ i ∈ range (2*m), if active m c i then a i else 0 := by
  let flux : ℕ → ℝ := fun j => if j = 0 then 0 else
    if active m c (j-1) then w (j-1)-a (j-1) else 0
  have eq (i : ℕ) (hi : i < 2*m) :
      w i = (if active m c i then a i else 0) + (flux (i+1)-flux i) := by
    unfold flux
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    by_cases hp : active m c i
    · rw [ite_eq_left hp,ite_eq_left hp]
      by_cases hz : i = 0
      · rw [ite_eq_left hz];ring
      have hn : ¬ active m c (i-1) := by unfold active at *;omega
      simp only [ite_eq_right hz,ite_eq_right hn]
      ring
    rw [ite_eq_right hp,ite_eq_right hp]
    by_cases hz : i = 0
    · rw [ite_eq_left hz,idle i hi hp (Or.inl hz)];ring
    rw [ite_eq_right hz]
    by_cases hprev : active m c (i-1)
    · rw [ite_eq_left hprev]
      have hh := pair _ hprev
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
      linarith
    rw [ite_eq_right hprev,idle i hi hp (Or.inr hprev)];ring
  have endflux : flux (2*m) = 0 := by
    unfold flux
    have he : ¬ active m c (2*m-1) := by unfold active;omega
    simp [he]
  rw [sum_congr rfl (fun i hi => eq i (mem_range.mp hi)),sum_add_distrib,
    sum_range_sub,endflux,show flux 0=0 by simp [flux],sub_zero,add_zero]

/-- Pairwise law of total variance. J is the conditional variance before
the command. x,y already incorporate that command. -/
def varianceStep (k : ℕ) (x y j l : ℝ) := mix k (j+x^2) (l+y^2) - (mix k x y)^2

structure Moments (m : ℕ) (v cmd J : Profile) : Prop where
  initial : ∀ i < 2*m, J 0 i = 0
  idle : ∀ c < 2*m, ∀ i < 2*m, ¬ active m c i → (i=0 ∨ ¬ active m c (i-1)) →
    J (c+1) i = J c i
  pair : ∀ c < 2*m, ∀ p, active m c p →
    let x := v c p + cmd c p
    let y := v c (p+1) + cmd c (p+1)
    let k := clementsK (2*m) p c
    J (c+1) p = varianceStep k x y (J c p) (J c (p+1)) ∧
    J (c+1) (p+1) = varianceStep k y x (J c (p+1)) (J c p)

def variance (m : ℕ) (J : Profile) (c : ℕ) := ∑ i ∈ range (2*m), J c i

lemma column (h : Moments m v cmd J) (hc : c < 2*m) :
    variance m J (c+1) - variance m J c = cost m v cmd c := by
  unfold variance cost
  rw [← sum_sub_distrib]
  apply sum_pairs
  · intro i hi
    obtain ⟨hl,hr⟩ := h.pair c hc i hi
    rw [hl,hr]
    unfold varianceStep
    have ht := local_variance (clementsK (2*m) i c) (v c i+cmd c i)
      (v c (i+1)+cmd c (i+1)) (J c i + (v c i+cmd c i)^2)
      (J c (i+1)+(v c (i+1)+cmd c (i+1))^2) 0
    linarith
  intro i hi h1 h2
  exact sub_eq_zero.mpr (h.idle c hc i hi h1 h2)

theorem telescope (h : Moments m v cmd J) :
    variance m J (2*m) = ∑ j ∈ range m, (cost m v cmd (2*j) + cost m v cmd (2*j+1)) := by
  have hi : variance m J 0 = 0 := sum_eq_zero (fun i hi => h.initial i (mem_range.mp hi))
  have ht := sum_range_sub (fun j => variance m J (2*j)) m
  simp only [mul_zero,hi,sub_zero] at ht
  rw [← ht]
  refine sum_congr rfl fun j hj => ?_
  have he := mem_range.mp hj
  rw [← column h (by omega : 2*j < 2*m),← column h (by omega : 2*j+1 < 2*m),
    show 2*(j+1) = 2*j+1+1 by omega]
  ring

def terminal (m : ℕ) (v cmd J : Profile) (z : ℝ) :=
  ∑ i ∈ range (2*m), (J (2*m) i + (v (2*m) i + cmd (2*m) i - z)^2)

theorem accounting (h : Moments m v cmd J) (z : ℝ) :
    terminal m v cmd J z = risk m v cmd z := by
  unfold terminal risk
  rw [sum_add_distrib,← telescope h]
  rfl

/-- Build the Flow interface for either the sparse or dense comparison
from local moments and the final conditional mean-square observable. -/
def flow {ι : Type*} [Fintype ι] (v cmd f J : ι → Profile) (z : ι → ℝ)
    (tr : ∀ l, Transport m S (v l) (cmd l) (f l))
    (unit : ∀ j < m, ∑ l, (f l (2*j) 1)^2 = 1)
    (hs : ∀ l, Moments m (v l) (cmd l) (J l)) :
    Scale.Flow ι m S (∑ l, terminal m (v l) (cmd l) (J l) (z l)) :=
  ⟨v,cmd,f,z,tr,unit,sum_congr rfl (fun l _ => accounting (hs l) (z l))⟩

end
end PhotonicMesh.Budget
