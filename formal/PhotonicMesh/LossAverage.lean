import PhotonicMesh.LossSecant

/-! Interchanging the limit with a finite measure on compact program
parameters. The proof obtains domination from compactness, with no moment
bound on the rescaled infidelity supplied by the caller. -/
open Filter Topology Complex MeasureTheory
noncomputable section
namespace PhotonicMesh.Loss
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

lemma compact_mean (F : ℝ × Ω → ℝ) (h : Continuous F) :
    ContinuousAt (fun t => ∫ w, F (t,w) ∂μ) 0 := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_univ (X:=Ω))).exists_bound_of_continuousOn h.continuousOn
  apply continuousAt_of_dominated (bound:=fun _ => C)
  · exact Eventually.of_forall fun t =>
      (h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
      with t ht
    exact Eventually.of_forall fun w => hC (t,w) ⟨ht,Set.mem_univ w⟩
  · exact integrable_const _
  · exact Eventually.of_forall fun w =>
      (h.comp (continuous_id.prodMk continuous_const)).continuousAt

variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 700000
theorem averaged (gs : List (Ω → Stage ι)) (h : smooth gs)
    (hu : ∀ w, 0 < power (entries (base (program gs w)))) :
    Tendsto (fun t : ℝ => ∫ w,
      let u := entries (base (program gs w))
      power u * (1 - fidelity u (wave (program gs w) (-1) t)) / (4*t^2) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ w, curvature (entries (base (program gs w)))
        (entries (tangent (program gs w))) / 4 ∂μ)) := by
  let U (w : Ω) := entries (base (program gs w))
  let V (p : ℝ × Ω) := wave (program gs p.2) (-1) p.1
  let D (p : ℝ × Ω) := entries (secant p.1 (program gs p.2))
  have hv : Continuous V := continuous_pi fun i => (continuity gs h i.1 i.2).1
  have hd : Continuous D := continuous_pi fun i => (continuity gs h i.1 i.2).2
  have at0 (w : Ω) : V (0,w) = U w := by simp [V,wave,ideal,U]
  have h0 : Continuous U := by
    have he : U = fun w => V (0,w) := funext fun w => (at0 w).symm
    rw [he]
    exact hv.comp (continuous_const.prodMk continuous_id)
  let F (p : ℝ × Ω) := (power (U p.2) * power (D p) - normSq (ov (U p.2) (D p))) /
    (4 * max (power (U p.2)/2) (power (V p)))
  have hf : Continuous F := by
    have ho : Continuous (fun p => ov (U p.2) (D p)) :=
      continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (h0.comp continuous_snd)).star.mul
         ((continuous_apply i).comp hd))
    have a := cont_power.comp (h0.comp (continuous_snd (X:=ℝ)))
    have b := cont_power.comp hv
    refine ((a.mul (cont_power.comp hd)).sub (continuous_normSq.comp ho)).div
      (continuous_const.mul ((a.div_const 2).max b)) ?_
    intro p
    have hi : 0 < power (U p.2) := hu _
    exact mul_ne_zero (by norm_num) (ne_of_gt (lt_of_lt_of_le (half_pos hi) (le_max_left _ _)))
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ (Set.univ : Set Ω),
      power (U w)/2 < power (V (t,w)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro w _
    have a : Continuous (fun p : ℝ × Ω => power (U p.2) / 2) :=
      (cont_power.comp (h0.comp continuous_snd)).div_const _
    exact (a.continuousAt.eventually_lt (cont_power.comp hv).continuousAt
      (by simp only [at0]; exact half_lt_self (hu w)))
  have hz (w : Ω) : F (0,w) = curvature (U w) (entries (tangent (program gs w))) / 4 := by
    have he : D (0,w) = fun i => (-1:ℂ)*entries (tangent (program gs w)) i := by
      funext i; simp [D,at_zero,entries]
    have hn : 0 < power (U w) := hu _
    have e : F (0,w) = curvature (U w) (D (0,w)) / 4 := by
      simp only [F,at0,max_eq_right (half_le_self hn.le),curvature]
      field_simp
    rw [e,he,scaled,show normSq (-1) = 1 by simp,one_mul]
  have hl := (compact_mean μ F hf).continuousWithinAt (s:={0}ᶜ)
  change Tendsto _ _ (𝓝 (∫ w, F (0,w) ∂μ)) at hl
  simp_rw [hz] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,good.filter_mono nhdsWithin_le_nhds] with t ht hgood
  have ht' : t ≠ 0 := ht
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have hn : 0 < power (U w) := hu _
  have hh := hgood w (Set.mem_univ w)
  have hp : 0 < power (V (t,w)) := lt_trans (half_pos hn) hh
  have he : (fun i => U w i + t * D (t,w) i) = V (t,w) := by
    funext i
    have he := congrArg (fun A : Mat ι => A i.1 i.2) (factorization (program gs w) t)
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply] at he
    change U w i + t * D (t,w) i = V (t,w) i
    exact add_comm _ _ |>.trans (eq_sub_iff_add_eq.mp he)
  have e := determinant (U w) (D (t,w)) t
  rw [he] at e
  change F (t,w) = power (U w) * (1 - fidelity (U w) (V (t,w))) / (4*t^2)
  simp only [F,max_eq_right hh.le,fidelity]
  field_simp
  linear_combination -e
end PhotonicMesh.Loss
