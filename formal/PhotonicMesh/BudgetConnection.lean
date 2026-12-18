import PhotonicMesh.PathBalance

/-! Exact dissipation in the finite path space. Only the one-step block
action is needed, with no assumptions about conditional second moments. -/
namespace PhotonicMesh.Budget
open Finset PhotonicMesh.Rays
noncomputable section
variable {m : ℕ} {C : Chain (Fin (2*m))} {S : Finset ℕ}
abbrev Rails (m : ℕ) := Fin (2*m) → ℝ
def read (x : Rails m) (p : ℕ) := if hp : p < 2*m then x ⟨p,hp⟩ else 0

structure Columns (C : Chain (Fin (2*m))) : Prop where
  pair : ∀ c < 2*m, ∀ p, active m c p → ∀ x,
    let k := clementsK (2*m) p c
    read (push C c x) p = mix k (read x p) (read x (p+1)) ∧
    read (push C c x) (p+1) = mix k (read x (p+1)) (read x p)
  idle : ∀ c < 2*m, ∀ i < 2*m, ¬active m c i → (i=0 ∨ ¬active m c (i-1)) →
    ∀ x, read (push C c x) i = read x i

def phase (m : ℕ) (f : Profile) (c p : ℕ) :=
  if active m c p then f c p/2 else
  if p ≠ 0 ∧ active m c (p-1) then f c (p-1)/2 else 0
def reward (m : ℕ) (cmd f : Profile) (c : ℕ) : Rails m :=
  fun i => cmd c i.val + phase m f c i.val

def profile (C : Chain (Fin (2*m))) (cmd f : Profile) : Profile :=
  fun t => read (means C (reward m cmd f) t)

lemma lift_energy (x : Rails m) :
    energy x = ∑ p ∈ range (2*m), (read x p)^2 := by
  rw [energy,sum_fin_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  simp [read,mem_range.mp hi]

lemma before (cmd f : Profile) (c p : ℕ) (hp : p < 2*m) :
    read (means C (reward m cmd f) c + reward m cmd f c) p =
    profile C cmd f c p + cmd c p + phase m f c p := by
  simp [profile,read,hp,reward,add_assoc]

lemma charged (f : Profile) {c p : ℕ} (hp : active m c p) :
    phase m f c p = f c p/2 ∧ phase m f c (p+1) = f c p/2 := by
  have he : ¬active m c (p+1) := by unfold active at *; omega
  simp [phase,hp,he]

lemma propagation (h : Columns C) (cmd f : Profile)
    (absent : ∀ c, c ∉ S → ∀ i, cmd c i = 0) :
    Transport m S (profile C cmd f) cmd f := by
  constructor
  · intro i; simp [profile,means,read]
  · exact absent
  · intro j hj
    have hi : ¬active m (2*j) 0 := by unfold active; omega
    change read (means C _ (2*j+1)) 0 = _
    rw [means,h.idle _ (by omega) 0 (by omega) hi (Or.inl rfl),before _ _ _ _ (by omega)]
    simp [phase,hi]
  · intro c hc p hp
    let x := means C (reward m cmd f) c + reward m cmd f c
    have h0 := hp.1
    have e := h.pair c hc p hp x
    dsimp only [x] at e
    rw [before cmd f c p (by omega),before cmd f c (p+1) h0,
      (charged f hp).1,(charged f hp).2] at e
    have add (k : ℕ) (x y a : ℝ) : mix k (x+a) (y+a) = mix k x y + a := by
      unfold mix; field_simp; ring
    simp only [add] at e
    exact e

theorem path_increment (h : Columns C) (cmd f : Profile) (c : ℕ) (hc : c < 2*m) :
    leak C (reward m cmd f) c = cost m (profile C cmd f) cmd c := by
  rw [leak,lift_energy,lift_energy,means,← sum_sub_distrib,cost]
  apply sum_pairs
  · intro p hp
    obtain ⟨he,hd⟩ := h.pair c hc p hp (means C (reward m cmd f) c + reward m cmd f c)
    have h0 := hp.1
    rw [he,hd,before cmd f c p (by omega),before cmd f c (p+1) h0,
      (charged f hp).1,(charged f hp).2]
    unfold mix diss
    field_simp; ring
  · intro i hi h1 h2
    rw [h.idle c hc i hi h1 h2,sub_self]

def loss (L : Law C (2*m)) (cmd f : Profile) (z : ℝ) :=
  ‖pathSum L (reward m cmd f) (2*m) +
    command L (2*m) (fun i => cmd (2*m) i.val - z)‖^2

theorem loss_eq_risk (h : Columns C) (L : Law C (2*m)) (cmd f : Profile) (z : ℝ) :
    loss L cmd f z = risk m (profile C cmd f) cmd z := by
  rw [loss,path_balance _ _ _ le_rfl,lift_energy,risk]
  apply congrArg₂ (·+·)
  · rw [sum_congr rfl (fun c hc => path_increment h cmd f c (mem_range.mp hc))]
    generalize cost m (profile C cmd f) cmd = w
    suffices ∀ k : ℕ, ∑ i ∈ range (2*k), w i =
        ∑ j ∈ range k, (w (2*j) + w (2*j+1)) from this m
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]; ring
  · refine sum_congr rfl fun i hi => ?_
    simp [read,profile,mem_range.mp hi]; ring

def path_flow {ι : Type} [Fintype ι] (h : Columns C) (L : Law C (2*m))
    (cmd f : ι → Profile) (z : ι → ℝ)
    (absent : ∀ l c, c ∉ S → ∀ i, cmd l c i = 0)
    (unit : ∀ j < m, ∑ l, (f l (2*j) 1)^2 = 1) :
    Scale.Flow ι m S (∑ l, loss L (cmd l) (f l) (z l)) :=
  ⟨fun l => profile C (cmd l) (f l),cmd,f,z,
    fun l => propagation h _ _ (absent l),unit,sum_congr rfl (fun l _ => loss_eq_risk h L (cmd l) (f l) (z l))⟩

theorem path_floor {ι : Type} [Fintype ι] (hm : 2 ≤ m) (h : Columns C)
    (L : Law C (2*m)) (cmd f : ι → Profile) (z : ι → ℝ)
    (absent : ∀ l c, c ∉ S → ∀ i, cmd l c i = 0)
    (unit : ∀ j < m, ∑ l, (f l (2*j) 1)^2 = 1) :
    (m:ℝ) - S.card ≤ 30 * ∑ l, loss L (cmd l) (f l) (z l) :=
  Scale.dissipation hm (path_flow h L cmd f z absent unit)
end
end PhotonicMesh.Budget
