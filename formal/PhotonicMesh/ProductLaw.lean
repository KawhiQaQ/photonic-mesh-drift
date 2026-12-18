import PhotonicMesh.MeshMoment

/-! Raw integrals of complex products. The recursion draws the rightmost
gate first. At the leaves the whole ordered product is formed before either
conjugation or averaging. -/
open Matrix MeasureTheory
noncomputable section
namespace PhotonicMesh.Sample
variable {n : ℕ}
set_option maxHeartbeats 700000

lemma avg_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ → ℂ)
    (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    average (fun u t => ∑ i, f i u t) = ∑ i, average (f i) := by
  have h (i : ι) (u : ℝ) : Continuous (f i u) :=
    (hf i).comp (continuous_const.prodMk continuous_id)
  have step (u : ℝ) : phaseMean (fun t => ∑ i, f i u t) =
      ∑ i, phaseMean (f i u) := by
    unfold phaseMean
    rw [intervalIntegral.integral_finsetSum (f:= fun i => f i u)
      (fun i _ => (h i u).intervalIntegrable _ _),Finset.sum_div]
  have h' (i : ι) : Continuous (fun u => phaseMean (f i u)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (hf i) _ _).div_const _
  unfold average
  simp_rw [step]
  exact intervalIntegral.integral_finsetSum (f:=fun i u => phaseMean (f i u))
    (fun i _ => (h' i).intervalIntegrable _ _)

lemma avg_coeff (a b : ℂ) (f : ℝ → ℝ → ℂ) :
    average (fun u t => a * f u t * b) = a * average f * b := by
  have h (u : ℝ) : phaseMean (fun t => a * f u t * b) = a * phaseMean (f u) * b := by
    unfold phaseMean
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    ring
  unfold average
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

lemma gate_continuous (g : Gate n) (i j : R n) :
    Continuous (fun z : ℝ × ℝ => circuit g z.1 z.2 i j) := by
  have hp := g.pos
  have ht : Continuous (fun z : ℝ × ℝ => angle g.k z.1) := by
    have h := (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1)).rpow_const
      (p:=1/g.k) (fun _ => Or.inr (by positivity))
    exact continuous_const.mul (Real.continuous_arcsin.comp
      (Real.continuous_sqrt.comp (continuous_const.sub h)))
  have hM (r s : Fin 2) : Continuous (fun z : ℝ × ℝ => mziT (angle g.k z.1) z.2 r s) := by
    have hD (f : ℝ × ℝ → ℝ) (hc : Continuous f) (l q : Fin 2) :
        Continuous (fun z => phaseDiag (f z) l q) := by
      fin_cases l <;> fin_cases q <;> simp [phaseDiag] <;> fun_prop
    unfold mziT
    simp only [Matrix.mul_apply]
    apply continuous_finsetSum; intro a _
    refine Continuous.mul ?_ (hD _ continuous_snd _ _)
    apply continuous_finsetSum; intro b _
    refine Continuous.mul ?_ continuous_const
    apply continuous_finsetSum; intro c _
    exact continuous_const.mul (hD _ ht _ _)
  simp only [circuit,submatrix_apply,embed]
  cases g.order i <;> cases g.order j <;> simp <;> first | exact hM _ _ | exact continuous_const

lemma sandwich (A C : M n) (g : Gate n) (i j : R n) :
    average (fun u t => ((circuit g u t * C)ᴴ * A * (circuit g u t * C)) i j) =
    (Cᴴ * pull A g * C) i j := by
  let Q (u t : ℝ) := (circuit g u t)ᴴ * A * circuit g u t
  have hc (r s : R n) : Continuous (fun p : ℝ × ℝ => Q p.1 p.2 r s) := by
    simp only [Q,Matrix.mul_apply,Matrix.conjTranspose_apply]
    apply continuous_finsetSum; intro l _
    refine Continuous.mul ?_ (gate_continuous _ _ _)
    apply continuous_finsetSum; intro k _
    exact (gate_continuous g _ _).star.mul continuous_const
  let term (r s : R n) (u t : ℝ) := Cᴴ i r * Q u t r s * C s j
  have ht (r s) : Continuous (Function.uncurry (term r s)) :=
    (continuous_const.mul (hc r s)).mul continuous_const
  have rep (D : M n) : (Cᴴ * D * C) i j =
      ∑ s, ∑ r, Cᴴ i r * D r s * C s j := by
    simp only [Matrix.mul_apply,Finset.sum_mul]
  have eq (u t : ℝ) : ((circuit g u t * C)ᴴ * A * (circuit g u t * C)) i j =
      ∑ s, ∑ r, term r s u t := by
    change _ = ∑ s, ∑ r, Cᴴ i r * Q u t r s * C s j
    rw [← rep]
    simp only [Q,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [eq]
  rw [avg_sum (fun s u t => ∑ r, term r s u t) (by
    intro s
    exact continuous_finsetSum _ fun r _ => ht r s),rep]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [avg_sum (fun r => term r s) (fun r => ht r s)]
  exact Finset.sum_congr rfl fun r _ => avg_coeff _ _ (fun u t => Q u t r s)

def draw (A : M n) : List (Gate n) → M n → M n
  | [], C => Cᴴ * A * C
  | g::gs, C => Matrix.of fun i j =>
      average (fun u t => draw A gs (circuit g u t * C) i j)

theorem product_integral (A C : M n) (gs : List (Gate n)) :
    draw A gs C = Cᴴ * optical A gs.reverse * C := by
  induction gs generalizing C with
  | nil => rfl
  | cons g gs ih =>
    ext i j
    simp only [draw,Matrix.of_apply,ih,List.reverse_cons,optical,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    exact sandwich _ _ _ _ _

theorem optical_to_markov (gs : List (Gate n)) (d : R n → ℂ) :
    draw (diagonal d) gs.reverse 1 = diagonal (population d gs) := by
  rw [product_integral,List.reverse_reverse,mesh_pull]
  simp

end PhotonicMesh.Sample
