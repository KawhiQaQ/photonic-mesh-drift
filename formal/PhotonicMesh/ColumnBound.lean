import PhotonicMesh.ExponentialKernel

/-! Upper envelopes for arbitrary settings. The data of a centered Gram are
its nonnegative uncentered overlaps and the removed trace product. -/
namespace PhotonicMesh.Probe
open Finset MeasureTheory Real
noncomputable section

def response {n} (G T K : Grid n → Grid n → ℝ) :=
  ∑ i, ∑ j, (G i j - T i j) * K i j

structure OpticalGram {n} (G T : Grid n → Grid n → ℝ) : Prop where
  positive : ∀ i j, 0 ≤ G i j
  trace : ∀ i j, 0 ≤ T i j
  column : ∀ i (c : Fin n), ∑ p, G i (c,p) ≤ 1/2

theorem envelope {n} {G T : Grid n → Grid n → ℝ} (h : OpticalGram G T)
    (K : Grid n → Grid n → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (env : Fin n → Fin n → ℝ) (henv : ∀ i j, K i j ≤ env i.1 j.1)
    (hpos : ∀ c t, 0 ≤ env c t) {B : ℝ} (hs : ∀ c, ∑ t, env c t ≤ B) :
    response G T K ≤ (n:ℝ)^2 * B/2 := by
  unfold response
  calc
    _ ≤ ∑ _ : Grid n, B/2 := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j, G i j * K i j := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (sub_le_self _ (h.trace i j)) (hK i j)
        _ ≤ B/2 := by
          rw [Fintype.sum_prod_type]
          exact (column_envelope_upper (fun c p => G i (c,p)) (fun c p => K i (c,p))
            (env i.1) (1/2) (fun _ _ => h.positive _ _) (fun _ _ => henv _ _)
            (hpos i.1) (h.column i)).trans (by linarith [hs i.1])
    _ = _ := by simp [Grid]; ring

theorem bounded_kernel {n} {G T : Grid n → Grid n → ℝ} (h : OpticalGram G T)
    (K : Grid n → Grid n → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hu : ∀ i j, K i j ≤ 1) :
    response G T K ≤ (n:ℝ)^3 / 2 := by
  have hh := envelope h K hK (fun _ _ => 1) hu (by intros; norm_num)
    (B:=n) (by intros; simp)
  linarith

lemma radial_sum {n : ℕ} (c : Fin n) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ t : Fin n, f (Nat.dist c.val t.val) ≤
      f 0 + 2 * ∑ j ∈ range n, f (j+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => f (Nat.dist c.val t))]
  let k := n-(c.val+1)
  have he : n = c.val+1+k := by unfold k; omega
  have hleft : ∑ j ∈ range c.val, f (Nat.dist c.val j) =
      ∑ j ∈ range c.val, f (j+1) := by
    rw [← sum_range_reflect (fun j => f (j+1)) c.val]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [show Nat.dist c.val j = c.val-1-j+1 by unfold Nat.dist; omega]
  have hright : ∑ j ∈ range k, f (Nat.dist c.val (c.val+1+j)) =
      ∑ j ∈ range k, f (j+1) := by
    exact sum_congr rfl fun j _ => by rw [show Nat.dist c.val (c.val+1+j) = j+1 by
      unfold Nat.dist; omega]
  have bound (r : ℕ) (hr : r ≤ n) : ∑ j ∈ range r, f (j+1) ≤ ∑ j ∈ range n, f (j+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => hf _)
  rw [show range n = range (c.val+1+k) by rw [← he], sum_range_add, sum_range_succ, hleft,
      hright, Nat.dist_self, ← he]
  linarith [bound c.val c.isLt.le, bound k (by omega)]

lemma mass_nn (x : ℝ) : 0 ≤ Heat.mass x := by
  unfold Heat.mass
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun _ hs => (Heat.wpos _ hs).le

lemma mass_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Heat.mass y ≤ Heat.mass x := by
  apply setIntegral_mono_on (Heat.weight_int (hx.trans_le hxy))
    (Heat.weight_int hx) measurableSet_Ioi
  intro s hs
  have hp := Set.mem_Ioi.mp hs
  unfold Heat.weight
  gcongr

def thermalEnv (n : ℕ) (b c : ℝ) (d : ℕ) :=
  if d = 0 then Heat.mass (b/n) else Heat.mass (c*((d:ℝ)/n))

lemma thermal_entry {n : ℕ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (i j : Grid n) :
    mix (Heat.weight (b/n)) (c^2) time height i j ≤
      thermalEnv n b c (Nat.dist i.1.val j.1.val) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.1.isLt)
  have sqdist : (((Nat.dist i.1.val j.1.val):ℝ)/n)^2 = (time i-time j)^2 := by
    unfold time Nat.dist
    rw [← sub_div]
    rcases le_total i.1.val j.1.val with h|h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← neg_sub, neg_div, neg_sq]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  rw [bessel_mixture _ _ (by positivity)]
  unfold thermalEnv
  split
  · apply mass_anti (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  next hd =>
    have hdn : 0 < Nat.dist i.1.val j.1.val := Nat.pos_of_ne_zero hd
    apply mass_anti (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, sqdist]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (height i-height j)),
      sq_nonneg (b/(n:ℝ))]

theorem thermal_upper {n : ℕ} (hn : 1 < n) {G T : Grid n → Grid n → ℝ}
    (h : OpticalGram G T) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    response G T (mix (Heat.weight (b/n)) (c^2) time height) / Heat.mass (b/n) ≤
      (n:ℝ)^3 * (b⁻¹ + 2 + 2*(c⁻¹ + exp (-1) + 1)) /
        (2 * (exp (-1-b^2)*log n)) := by
  have hr : (1:ℝ) < n := by exact_mod_cast hn
  have hz := Heat.normalization hb hr.le
  have hp := Real.log_pos hr
  have hs : 0 < Heat.mass (b/n) := lt_of_lt_of_le (by positivity) hz.1
  have hnonneg (j : ℕ) : 0 ≤ thermalEnv n b c j := by
    unfold thermalEnv; split <;> exact mass_nn _
  have hbnd (a : Fin n) : ∑ t : Fin n, thermalEnv n b c (Nat.dist a.val t.val) ≤
      n * (b⁻¹ + 2 + 2*(c⁻¹ + exp (-1) + 1)) := by
    refine (radial_sum a _ hnonneg).trans ?_
    simp only [thermalEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith)
    have hh : exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [Heat.column_mass hc n, mul_nonneg (sub_nonneg.mpr hr.le) (inv_pos.mpr hb).le]
  have hnn (i j : Grid n) :
      0 ≤ mix (Heat.weight (b/n)) (c^2) time height i j := by
    rw [bessel_mixture _ _ (by positivity)]
    exact mass_nn _
  have hu := envelope h _ hnn (fun a t => thermalEnv n b c (Nat.dist a.val t.val))
    (thermal_entry hb hc) (fun _ _ => hnonneg _) hbnd
  rw [← div_div]
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) hz.1

end
end PhotonicMesh.Probe
