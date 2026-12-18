import PhotonicMesh.Optimum

/-! The dissipation identity removes the large logarithmic threshold in
the smooth wall argument. It also gives a two-sided dense comparison. -/
namespace PhotonicMesh.Scale
open Finset Real PhotonicMesh.Pack PhotonicMesh.Screens PhotonicMesh.Route
open PhotonicMesh.Predict PhotonicMesh.Bridge
noncomputable section
variable {H E Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω] [Fintype ι]
    {V : ℕ → Submodule ℝ H} {f : ℕ → H} {m k q r w : ℕ} {ρ C c D R : ℝ} {K : ℕ → Mat r}

/-- Coordinatewise conditional means for a given realized residual.
The final screen can include the constant phase offset. -/
structure Flow (ι : Type*) [Fintype ι] (m : ℕ) (S : Finset ℕ) (R : ℝ) where
  v : ι → Budget.Profile
  cmd : ι → Budget.Profile
  sample : ι → Budget.Profile
  offset : ι → ℝ
  trace : ∀ l, Budget.Transport m S (v l) (cmd l) (sample l)
  unit : ∀ j < m, ∑ l, (sample l (2*j) 1)^2 = 1
  identity : R = ∑ l, Budget.risk m (v l) (cmd l) (offset l)

lemma dissipation {S : Finset ℕ} (hm : 2 ≤ m) (v : Flow ι m S R) :
    (m:ℝ) - S.card ≤ 30*R := by
  rw [v.identity]
  exact Budget.finite_budget hm _ _ _ _ v.trace v.unit

theorem uniform_wall (h : separates V) (hf : ∀ i, f i ∈ V i)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 64*S.card ≤ 2*m)
    (g : ℕ → H) (hg : ∀ t, g t ∈ V t)
    (flow : Flow ι m S (‖global (2*m) f g S‖^2))
    (hw : w = Nat.sqrt (2*m/S.card)) {L : ℕ → ℕ → ℝ}
    (hc : 0 ≤ C) (hL : closeToOne L w (↑(2*m:ℕ)) C)
    (view : ∀ i < (2*m)/(2*w), WallView H E Ω (2*m) w (left 0 (2*w) i) V f L) :
    rim (2*m) S.card ≤ (256+120*(15+64*C^2))*‖global (2*m) f g S‖^2 := by
  have he := dissipation (by omega : 2 ≤ m) flow
  have hn' : (↑(2*m:ℕ):ℝ) ≤ 120*‖global (2*m) f g S‖^2 := by
    have hh : 2*(S.card:ℝ) ≤ m := by exact_mod_cast (by omega : 2*S.card ≤ m)
    push_cast
    linarith
  have ht := wall_spacing h hf hg S hk hn hw hc hL view
  unfold rim
  linarith [mul_le_mul_of_nonneg_left hn' (show 0 ≤ 15+64*C^2 by positivity)]

theorem uniform_smooth (h : separates V) (hf : ∀ i, f i ∈ V i)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 4096*S.card ≤ 2*m)
    (g : ℕ → H) (hg : ∀ t, g t ∈ V t)
    (flow : Flow ι m S (‖global (2*m) f g S‖^2))
    (hw : w = Nat.sqrt (2*m/S.card)) {L : ℕ → ℕ → ℝ}
    (hc : 0 ≤ C) (hL : closeToOne L w (↑(2*m:ℕ)) C)
    (view : ∀ i < (2*m)/(2*w), WallView H E Ω (2*m) w (left 0 (2*w) i) V f L)
    (hr : r = (2*m)/(4096*S.card)) (hp : 0 ≤ ρ) (hc' : 0 < c)
    (hK : floorAt r K (c*(r:ℝ)^2*ρ))
    (turns : ∀ i < 2*S.card, TurnView H E Ω (2*m) S.card r (left ((2*m)/4) (16*r) i) V f K) :
    J (2*m) S.card r ρ ≤ (256+120*(15+64*C^2)+1006632960/c)*‖global (2*m) f g S‖^2 := by
  obtain ⟨hrp,hs,_⟩ := dimensions hk hn hr
  rw [J,add_mul]
  exact add_le_add (uniform_wall h hf S hk (by omega) g hg flow hw hc hL view)
    (convert_bulk hk hn hr hp hc' (bulk_lower h hf hg S hk hrp hs hK (by positivity) turns))

theorem dense_comparison (h : separates V) (hf : ∀ i, f i ∈ V i)
    (he : ∀ i < 2*m, f i ∈ V (i+1)) (hm : 2 ≤ m)
    (hq : 4*q ≤ m) (hd : 0 ≤ D) (hc : D*log (↑(2*m:ℕ):ℝ) ≤ C)
    (views : ∀ a ∈ dense m q, ∀ b, a < b → b ≤ 2*m → b-a ≤ 4 →
      Input H E Ω V f (2*m) a b a D)
    (opt : optimum V f (2*m) (m-q) R)
    (flows : ∀ S ∈ valid (2*m) (m-q), ∀ g, (∀ t,g t ∈ V t) →
      Flow ι m S (‖global (2*m) f g S‖^2)) :
    (q:ℝ)/30 ≤ R ∧ R ≤ 4*q*(6*log 5 + 96*864*C) := by
  constructor
  · obtain ⟨S,hs,g,hg,heq⟩ := opt.1
    have hh := dissipation hm (flows S hs g hg)
    rw [heq,(mem_powersetCard.mp hs).2,Nat.cast_sub (by omega : q ≤ m)] at hh
    linarith
  obtain ⟨hcard,g,hg,hu⟩ := dense_upper h hf he hq hd (fun a ha b hab hbn hh =>
    (construct (views a ha b hab hbn hh).path (views a ha b hab hbn hh).increments).some)
  have hvalid : dense m q ∈ valid (2*m) (m-q) := by
    refine mem_powersetCard.mpr ⟨fun t ht => mem_range.mpr ?_,hcard⟩
    have hx := ((in_staggered m t).mp (mem_sdiff.mp ht).1).1
    omega
  exact ((opt.2 _ hvalid g hg).trans hu).trans
    (mul_le_mul_of_nonneg_left (dense_cost hm hd hc) (by positivity))

end
end PhotonicMesh.Scale
