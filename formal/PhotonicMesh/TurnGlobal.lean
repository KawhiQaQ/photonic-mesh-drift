import PhotonicMesh.TurnPacking

/-! Whole-mesh bound on all k-screen designs under the finite path model.
The kernel hypothesis specifies Gram entries, never a bound on the risk. -/
namespace PhotonicMesh.Route
noncomputable section
open Real Finset PhotonicMesh.Pack PhotonicMesh.Screens PhotonicMesh.Probe PhotonicMesh.Turn
variable {k r n c : ℕ} {E Ω H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {V : ℕ → Submodule ℝ H} {f g : ℕ → H}

abbrev Mat (r : ℕ) := (Fin (16*r) ⊕ Fin (16*r)) → (Fin (16*r) ⊕ Fin (16*r)) → ℝ

/-- K s is the covariance on the two probe-relative tent edges. -/
structure TurnView (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (n k r c : ℕ) (V : ℕ → Submodule ℝ H) (f : ℕ → H) (K : ℕ → Mat r) where
  μ : Ω → ℝ
  X : ℕ → Ω → ℕ
  Y : Ω → E
  F : ℕ → ℕ → E
  model : View H E Ω (V c) (V (c+16*r)) (crop f c (c+16*r)) μ (X 0) (X (16*r)) Y
  seg : Segment n c (16*r) μ X Y F
  covariance : ∀ z : Index k r, ∀ i j, inner ℝ (pair F c z i) (pair F c z j) = K (turn z) i j

def floorAt (r : ℕ) (K : ℕ → Mat r) (B : ℝ) :=
  ∀ s, s+r ≤ 16*r → B ≤ qform (K s) (signed (16*r))

lemma local_lower {K : ℕ → Mat r} (w : TurnView H E Ω n k r c V f K)
    (hl : 256*r*k ≤ c) (hu : 256*r*k+c+16*r ≤ n) (hr : 0 < r)
    {B : ℝ} (hb : floorAt r K B) :
    (r:ℝ)*(harmonic k:ℝ)*B/40960 ≤ ‖residual V f c (c+16*r)‖^2 := by
  obtain ⟨P,Q,he⟩ := realize _ _ _ _ w.model
  rw [he]
  apply pay_window w.seg hl hu P Q hr
  intro z
  unfold power
  simp only [w.covariance]
  exact hb _ (by unfold turn; have := z.2.2.isLt; omega)

theorem bulk_lower (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hr : 0 < r) (hn : 4096*r*S.card ≤ n)
    {K : ℕ → Mat r} {B : ℝ} (hb : floorAt r K B) (hb' : 0 ≤ B)
    (view : ∀ i < 2*S.card, TurnView H E Ω n S.card r (left (n/4) (16*r) i) V f K) :
    (S.card:ℝ)*r*(harmonic S.card:ℝ)*B/40960 ≤ ‖global n f g S‖^2 := by
  have hs : r ≤ r*S.card := Nat.le_mul_of_pos_right r hk
  have hu : 256*r*S.card + (n/4 + 2*S.card*(16*r)) + 16*r ≤ n := by
    rw [show 2*S.card*(16*r) = 32*(r*S.card) by ring,mul_assoc 256]
    rw [mul_assoc 4096] at hn
    omega
  have hl : 256*r*S.card ≤ n/4 := by rw [mul_assoc 256];rw [mul_assoc 4096] at hn; omega
  have hH : 0 ≤ (harmonic S.card:ℝ) := le_trans
    (log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) S.card]))
    (log_add_one_le_harmonic S.card)
  have hx := tiled_lower h hf hg S (n:=n) (a:=n/4) (d:=16*r) (M:=2*S.card)
    (by omega) (by omega) (show 0 ≤ (r:ℝ)*(harmonic S.card:ℝ)*B/40960 by positivity)
    (fun i hi => local_lower (view i hi) (by unfold left;omega)
      (by unfold left;have := Nat.mul_le_mul_right (16*r) hi.le;omega) hr hb)
  push_cast at hx
  linarith

theorem gaussian_price {a N : ℝ} (ha : 0 < a) (hn : 0 < N) (hr : (↑(16*r:ℕ):ℝ) ≤ N) :
    floorAt r (fun s => gauss a (xx (16*r) s N) (yy (16*r) s r N 1))
      (floorPower r N 1 a) := by
  intro s hs
  exact full_tent hs (by omega) hn (by norm_num) (div_le_one_of_le₀ hr hn.le)
    ha (by nlinarith) (by nlinarith)

theorem laplace_price {a N L : ℝ} (ha : 0 < a) (hn : 0 < N) (hl : 0 < L)
    (hsz : (↑(16*r:ℕ):ℝ)/N ≤ L) (hm : L ≤ 1) :
    floorAt r (fun s => laplace a (xx (16*r) s N) (yy (16*r) s r N L))
      (L * exp (-4) * floorPower r N L (a^2) / gaussianMass) := by
  intro s hs
  rw [div_le_iff₀ (show 0 < gaussianMass by unfold gaussianMass; positivity),mul_comm _ gaussianMass]
  exact exponential_tent hs (by omega) hn hl hsz hm ha

theorem thermal_price {a N L b D : ℝ} (ha : 0 < a) (hn : 0 < N) (hl : 0 < L)
    (hsz : (↑(16*r:ℕ):ℝ)/N ≤ L) (hm : L ≤ 1) (hm' : 1 ≤ N*L) (hb : 0 < b) (hd : 0 < D) :
    floorAt r (fun s i j => mix (Heat.weight (b/N)) a (xx (16*r) s N) (yy (16*r) s r N L) i j / D)
      (exp (-4-b^2)/2 * floorPower r N L a / D) := by
  intro s hs
  refine (div_le_div_of_nonneg_right (thermal_tent hs (by omega) hn hl hsz hm hm' hb ha) hd.le).trans ?_
  simp only [qform,Finset.sum_div,mul_div_assoc,le_refl]

end
end PhotonicMesh.Route
