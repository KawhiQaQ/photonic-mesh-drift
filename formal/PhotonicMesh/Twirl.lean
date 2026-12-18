import PhotonicMesh.FlatWord
import PhotonicMesh.ProductLaw

/-! First conjugation moment of a mesh including independent output phases.
This result only needs the adjacent reversal certificate, not a Haar theorem. -/
open Matrix Complex PhotonicMesh.Sorting
noncomputable section
namespace PhotonicMesh.Sample
variable {n : ℕ}
abbrev Chart (n : ℕ) := R n ≃ Fin (n+2)

def aligns (e : Chart n) (g : Gate n) (a : Op) : Prop :=
  (e (g.order.symm (.inl 0))).val = a.1 ∧
  (e (g.order.symm (.inl 1))).val = a.1+1 ∧ g.k = a.2

lemma align_step {e : Chart n} {g : Gate n} {p k : ℕ} (h : aligns e g (p,k))
    (v : Vec) (i : R n) :
    mix g (fun j => v (e j).val) i = update p k v (e i).val := by
  obtain ⟨a,rfl⟩ := g.order.symm.surjective i
  obtain ⟨h₀,h₁,hk⟩ := h
  change _ = p at h₀
  change _ = p+1 at h₁
  change g.k = (k:ℝ) at hk
  cases a with
  | inl a =>
    fin_cases a <;> simp [mix,update,h₀,h₁,hk]
  | inr j =>
    have hne (r : Fin 2) : (e (g.order.symm (.inr j))).val ≠
        (e (g.order.symm (.inl r))).val := by
      intro eq
      cases g.order.symm.injective (e.injective (Fin.ext eq))
    have a := hne 0
    have b := hne 1
    rw [h₀] at a
    rw [h₁] at b
    simp [mix,update,a,b]

lemma align_word {e : Chart n} {gs : List (Gate n)} {ops : List Op}
    (ha : List.Forall₂ (aligns e) gs ops) (v : Vec) (i : R n) :
    population (fun j => v (e j).val) gs i = execute ops v (e i).val := by
  induction ha generalizing v with
  | nil => rfl
  | @cons g op gs ops h _ ih =>
    obtain ⟨p,k⟩ := op
    change population (mix g _) gs i = execute _ _ _
    rw [funext (align_step h v),execute]
    exact ih _

theorem flat_population {e : Chart n} {gs : List (Gate n)} {ops : List Op}
    (ha : List.Forall₂ (aligns e) gs ops)
    (hw : Wiring (n+2) (initial (n+2)) ops (reversed (n+2)))
    (d : R n → ℂ) (i : R n) :
    population d gs i = (∑ j, d j) / ((n+2:ℕ):ℂ) := by
  let v : Vec := fun j => if h : j < n+2 then d (e.symm ⟨j,h⟩) else 0
  have he (j : R n) : v (e j).val = d j := by simp [v]
  have hsum : pre v (n+2) = ∑ j, d j := by
    rw [pre,← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv e d (fun i => v i.val) (fun j => (he j).symm)).symm
  rw [← hsum,← flat hw v _ (e i).isLt,← align_word ha]
  simp_rw [he]

def outputPhase (r : R n) (t : ℝ) : M n :=
  diagonal (fun i => if i = r then exp (I*t) else 1)

def wash (A : M n) (r : R n) : M n :=
  Matrix.of fun i j => phaseMean (fun t => ((outputPhase r t)ᴴ * A * outputPhase r t) i j)

lemma wash_entry (A : M n) (r i j : R n) :
    wash A r i j = if i = j then A i j else if i = r ∨ j = r then 0 else A i j := by
  have hc (t : ℝ) : star (exp (I*t)) = exp (-I*t) := by
    rw [← starRingEnd_apply,← Complex.exp_conj]; simp
  have both (t : ℝ) : exp (-I*t)*A i j*exp (I*t) = A i j := by
    rw [mul_right_comm,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]
  simp only [wash,Matrix.of_apply,outputPhase,diagonal_conjTranspose,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
  by_cases a : i = r <;> by_cases b : j = r
  · simp only [ite_eq_left a,ite_eq_left b,hc,both,constant,ite_eq_left (a.trans b.symm)]
  · simp only [ite_eq_left a,ite_eq_right b,hc,mul_one,ite_eq_right (show i ≠ j from fun h => b (h.symm.trans a)),
      ite_eq_left (Or.inl a : i = r ∨ j = r)]
    exact fourier (-I) (Or.inr rfl) _
  · simp only [ite_eq_right a,ite_eq_left b,star_one,one_mul,ite_eq_right (show i ≠ j from fun h => a (h.trans b)),
      ite_eq_left (Or.inr b : i = r ∨ j = r)]
    simp_rw [mul_comm (A i j)]
    exact fourier I (Or.inl rfl) _
  · simp [a,b,constant]

theorem output_mean (A : M n) (rs : List (R n)) (hr : ∀ i, i ∈ rs) :
    rs.foldl wash A = diagonal (fun i => A i i) := by
  ext i j
  have aux (ls : List (R n)) (B : M n) :
      ls.foldl wash B i j = if i = j then B i j else
        if i ∈ ls ∨ j ∈ ls then 0 else B i j := by
    induction ls generalizing B with
    | nil => simp
    | cons r ls ih =>
      rw [List.foldl_cons,ih,wash_entry]
      simp only [List.mem_cons]
      split_ifs <;> grind
  rw [aux,Matrix.diagonal_apply]
  by_cases eq : i = j <;> simp [eq,hr]

theorem sampler_twirl {e : Chart n} {gs : List (Gate n)} {ops : List Op}
    (ha : List.Forall₂ (aligns e) gs ops)
    (hw : Wiring (n+2) (initial (n+2)) ops (reversed (n+2)))
    (rs : List (R n)) (hr : ∀ i, i ∈ rs) (A : M n) :
    draw (rs.foldl wash A) gs.reverse 1 =
      diagonal (fun _ => A.trace / ((n+2:ℕ):ℂ)) := by
  rw [output_mean A rs hr,optical_to_markov]
  exact congrArg diagonal (funext (flat_population ha hw _))

theorem sampler_gap {e : Chart n} {gs : List (Gate n)} {ops : List Op}
    (ha : List.Forall₂ (aligns e) gs ops)
    (hw : Wiring (n+2) (initial (n+2)) ops (reversed (n+2)))
    (rs : List (R n)) (hr : ∀ i, i ∈ rs) (A B : M n) (hz : A.trace = 0) :
    (draw (rs.foldl wash A) gs.reverse 1 * B).trace = 0 := by
  rw [sampler_twirl ha hw _ hr,hz]
  simp
end PhotonicMesh.Sample
