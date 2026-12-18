import PhotonicMesh.LossProduct

/-! The divided difference is jointly continuous in the programmed
blocks and the drive, including at zero. This will justify averaging. -/
open Matrix Complex
noncomputable section
namespace PhotonicMesh.Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def factor (t : ℝ) : ℂ := exp (-1*t)
def rate := dslope factor 0

lemma rate_cont : Continuous rate := by
  have h : HasDerivAt factor (-1) 0 := by
    unfold factor
    simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul (-1:ℂ)).cexp.comp_ofReal (z:=0))
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl|ht
  · exact continuousAt_dslope_same.mpr h.differentiableAt
  · exact (continuousAt_dslope_of_ne ht).mpr (by unfold factor; fun_prop)

lemma rate_id (t : ℝ) : t * rate t = factor t - 1 := by
  by_cases h : t = 0
  · simp [h,factor]
  · have hn : (t:ℂ) ≠ 0 := by exact_mod_cast h
    rw [rate,dslope_of_ne factor h,slope_def_module,Complex.real_smul,sub_zero,
      Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    simp [factor]

def secant (t : ℝ) : List (Stage ι) → Mat ι
  | [] => 0
  | g::gs => (rate t • g.2) * transfer (-1) t gs + (g.1 + g.2) * secant t gs

lemma at_zero (l : List (Stage ι)) : secant 0 l = -tangent l := by
  have h : HasDerivAt factor (-1) 0 := by
    unfold factor
    simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul (-1:ℂ)).cexp.comp_ofReal (z:=0))
  induction l with
  | nil => simp [secant,tangent]
  | cons g gs ih =>
    simp [secant,tangent,rate,dslope_same,h.deriv,ideal,ih,add_comm]

lemma factorization (l : List (Stage ι)) (t : ℝ) :
    (t:ℂ) • secant t l = transfer (-1) t l - base l := by
  induction l with
  | nil => simp [secant,base,transfer]
  | cons g gs ih =>
    have hb : base (g::gs) = (g.1 + g.2) * base gs := by simp [base,transfer]
    rw [secant,smul_add,← smul_mul_assoc,smul_smul,rate_id,← mul_smul_comm,ih,hb,transfer]
    simp only [factor,sub_smul,one_smul,sub_mul,mul_sub,add_mul]
    abel

variable {Ω : Type} [TopologicalSpace Ω]
def program (gs : List (Ω → Stage ι)) (w : Ω) := gs.map (fun g => g w)
def smooth (gs : List (Ω → Stage ι)) := ∀ g ∈ gs, ∀ i j,
    Continuous (fun w => (g w).1 i j) ∧ Continuous (fun w => (g w).2 i j)

lemma continuity (gs : List (Ω → Stage ι)) (h : smooth gs) (i j : ι) :
    Continuous (fun p : ℝ × Ω => transfer (-1) p.1 (program gs p.2) i j) ∧
    Continuous (fun p : ℝ × Ω => secant p.1 (program gs p.2) i j) := by
  induction gs generalizing i with
  | nil => simp only [program,List.map_nil,transfer,secant]; exact ⟨continuous_const,continuous_const⟩
  | cons g gs ih =>
    have hs : smooth gs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hc (k) := h g (List.mem_cons_self ..) i k
    simp only [program,List.map_cons,transfer,secant,Matrix.mul_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    constructor
    · exact continuous_finsetSum _ fun k _ =>
        (((hc k).1.comp continuous_snd).add
          ((show Continuous (fun p : ℝ × Ω => exp (-1*p.1)) by fun_prop).mul
            ((hc k).2.comp continuous_snd))).mul (ih hs k).1
    · apply Continuous.add
      · exact continuous_finsetSum _ fun k _ =>
          ((rate_cont.comp continuous_fst).mul ((hc k).2.comp continuous_snd)).mul (ih hs k).1
      · exact continuous_finsetSum _ fun k _ =>
          (((hc k).1.add (hc k).2).comp continuous_snd).mul (ih hs k).2
end PhotonicMesh.Loss
