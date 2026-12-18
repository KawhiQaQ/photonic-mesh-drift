import PhotonicMesh.SpacingUpper

/-! Construct the calibration predictor from a one-step crossing rule.
Local times may run in reverse. The lifted cut space contains any command
indexed by the known endpoint rail. -/
namespace PhotonicMesh.Predict
noncomputable section
open Finset Real PhotonicMesh.Bridge PhotonicMesh.Pack
variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {n a b t : ℕ} {D : ℝ}

def follow (move : ℕ → ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | j+1 => move j (follow move i j)

def pathSum {h : ℕ} (F : Fin h → ℕ → E) (y : ℕ → ℕ) := ∑ j, F j (y j.val)

def addBack (w : ℕ) (X : ℕ → Ω → ℕ) (R : ℕ → Ω → E) (x : Ω) :=
  ∑ j ∈ range w, mark X j x • R j x

omit [Fintype Ω] in
lemma missed_bound {w : ℕ} {R : ℕ → Ω → E} (X : ℕ → Ω → ℕ)
    (hr : ∀ j < w, ∀ x, ‖R j x‖ ≤ 1) (x : Ω) :
    ‖addBack w X R x‖ ≤ total w X x := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  unfold mark
  split
  · rw [one_smul];exact hr _ (mem_range.mp hj) x
  simp

/-- This input gives the raw field samples, two marginal wall laws and
one-step transitions. No conditioned mean or risk estimate is supplied. -/
structure Paths (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (V : ℕ → Submodule ℝ H) (f : ℕ → H) (n a b t : ℕ) where
  μ : Ω → ℝ
  Y : Ω → ℕ → ℕ
  B : ℕ → ℕ → Finset Ω
  law : Rays n a b μ (fun x => Y x 0) B
  move : ℕ → ℕ → ℕ
  update : ∀ x j, j < b-a → Y x (j+1) = move j (Y x j) ∨
    ∃ s ∈ Ico a b, ∃ p < n, x ∈ B s p
  F : Fin (b-a) → ℕ → E
  w : ℕ
  count : w ≤ b-a
  U : ℕ → Ω → ℕ
  L : ℕ → Ω → ℕ
  top : Wall w μ U
  bot : Wall w μ L
  up : ℕ → Ω → E
  dn : ℕ → Ω → E
  normUp : ∀ j < w, ∀ x, ‖up j x‖ ≤ 1
  normDn : ∀ j < w, ∀ x, ‖dn j x‖ ≤ 1
  see : H →ₗ[ℝ] (Ω → E)
  iso : ∀ z, ‖z‖^2 = avg μ (fun x => ‖see z x‖^2)
  field : ∀ x, see (crop f a b) x = (1/2:ℝ) •
    (pathSum F (Y x) - (addBack w U up x + addBack w L dn x))
  complete : ∀ q : ℕ → E, ∃ z ∈ V t, ∀ x, see z x = q (Y x 0)

def diff (v : Paths H E Ω V f n a b t) (x : Ω) (j : Fin (b-a)) :=
  v.F j (v.Y x j.val) - v.F j (follow v.move (v.Y x 0) j.val)

theorem exact_until_turn (v : Paths H E Ω V f n a b t) (x : Ω)
    (h : ∀ s ∈ Ico a b, ∀ p < n, x ∉ v.B s p) (j : Fin (b-a)) :
    diff v x j = 0 := by
  have he (i : ℕ) (hi : i ≤ b-a) : v.Y x i = follow v.move (v.Y x 0) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rcases v.update x i hi with eq|⟨s,hs,p,hp,hb⟩
      · rw [eq,follow,← ih (by omega)]
      exact (h s hs p hp hb).elim
  unfold diff
  rw [he j.val j.isLt.le,sub_self]

def couple (v : Paths H E Ω V f n a b t) (hc : ∀ x, envelope (diff v x) D) :
    Coupling E Ω n a b D where
  μ := v.μ
  X := fun x => v.Y x 0
  B := v.B
  law := v.law
  w := v.w
  defect := v.count
  upper := v.U
  lower := v.L
  top := v.top
  bot := v.bot
  M := fun x => addBack v.w v.U v.up x + addBack v.w v.L v.dn x
  miss := fun x => (norm_add_le _ _).trans (add_le_add (missed_bound v.U v.normUp x)
    (missed_bound v.L v.normDn x))
  G := diff v
  cov := hc
  cross := exact_until_turn v

theorem construct (v : Paths H E Ω V f n a b t) (hc : ∀ x, envelope (diff v x) D) :
    Nonempty (Decoder H E Ω V f n a b t D) := by
  obtain ⟨cmd,hcmd,he⟩ := v.complete (fun i => (1/2:ℝ) • pathSum v.F (follow v.move i))
  refine ⟨⟨couple v hc,v.see,v.iso,cmd,hcmd,?_⟩⟩
  intro x
  rw [map_sub,Pi.sub_apply,v.field,he]
  simp only [couple,diff,pathSum,sum_sub_distrib,← smul_sub]
  congr 1
  abel

end
end PhotonicMesh.Predict
