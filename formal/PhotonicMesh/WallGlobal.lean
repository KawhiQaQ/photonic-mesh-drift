import PhotonicMesh.LowerPack
import PhotonicMesh.WallFreeze

/-! On the cut-space model a wall window is an isometric path representation
of the cut observables and the local rewards. There is no lower bound
assumption on their norms. -/
namespace PhotonicMesh.Pack
noncomputable section
open Finset Real PhotonicMesh.Bridge PhotonicMesh.Screens

variable {H E Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]

/-- Track the images of endpoint screens and the crop. -/
structure View (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (A B : Submodule ℝ H) (f : H) (μ : Ω → ℝ) (l r : Ω → ℕ) (Y : Ω → E) where
  see : H →ₗ[ℝ] (Ω → E)
  iso : ∀ z, ‖z‖^2 = avg μ (fun x => ‖see z x‖^2)
  output : ∀ x, see f x = Y x
  start : ∀ z ∈ A, ∃ g : ℕ → E, ∀ x, see z x = g (l x)
  finish : ∀ z ∈ B, ∃ g : ℕ → E, ∀ x, see z x = g (r x)

variable {V : ℕ → Submodule ℝ H} {f g : ℕ → H} {n a d w : ℕ}

theorem realize (μ : Ω → ℝ) (l r : Ω → ℕ) (Y : Ω → E)
    (v : View H E Ω (V a) (V (a+d)) (crop f a (a+d)) μ l r Y) :
    ∃ P Q : ℕ → E, ‖residual V f a (a+d)‖^2 =
      avg μ (fun x => ‖Y x - (P (l x)+Q (r x))‖^2) := by
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp
    ((V a ⊔ V (a+d)).starProjection_apply_mem (crop f a (a+d)))
  obtain ⟨P,hP⟩ := v.start p hp
  obtain ⟨Q,hQ⟩ := v.finish q hq
  refine ⟨P,Q,?_⟩
  rw [v.iso]
  simp only [residual,← he,map_sub,map_add,Pi.sub_apply,Pi.add_apply,v.output,hP,hQ]

structure WallView (H E Ω : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    (n w a : ℕ) (V : ℕ → Submodule ℝ H) (f : ℕ → H) (K : ℕ → ℕ → ℝ) where
  μ : Ω → ℝ
  X : ℕ → Ω → ℕ
  P : ℕ → Ω → E
  Q : ℕ → Ω → E
  probe : E
  wall : Wall w μ X
  strip : Strip n w X P Q probe K
  model : View H E Ω (V a) (V (a+2*w)) (crop f a (a+2*w))
    μ (X 0) (X w) (reward w P Q)

variable {K : ℕ → ℕ → ℝ} {C : ℝ}

theorem wall_price (v : WallView H E Ω n w a V f K) (hk : closeToOne K w n C)
    (hc : 0 ≤ C) (hs : (w:ℝ)^2 ≤ n) :
    (w:ℝ)*log (w+1) ≤ (7+32*C^2)*w + 32*‖residual V f a (a+2*w)‖^2 := by
  obtain ⟨P,Q,he⟩ := realize _ _ _ _ v.model
  rw [he]
  exact local_wall v.wall v.strip hk hc hs (fun i j => P i + Q j)

lemma room_for_blocks {k w n : ℕ} (hk : 1 ≤ k) (hw : 8 ≤ w) (hs : w^2*k ≤ n) :
    (n:ℝ) ≤ 4*w*((↑(n/(2*w):ℕ):ℝ) - k) := by
  let M := n/(2*w)
  have h1 : n < (M+1)*(2*w) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*w)).mp
    (Nat.lt_succ_self M)
  have h2 : 8*w*k ≤ n := le_trans (Nat.mul_le_mul_right k (by nlinarith)) hs
  have h3 : w ≤ w*k := Nat.le_mul_of_pos_right w hk
  have h4 : n+4*w*k ≤ 4*w*M := by
    rw [Nat.add_mul] at h1
    nlinarith
  rw [mul_sub,le_sub_iff_add_le]
  exact_mod_cast h4

/-- Finite lower bound, uniform in all selected positions and commands.
For w=floor(sqrt(n/k)) the logarithm is half the log of the spacing up
to a bounded additive error. -/
theorem wall_lower (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hw : 8 ≤ w) (hs : w^2*S.card ≤ n)
    (hc : 0 ≤ C) (hK : closeToOne K w n C)
    (view : ∀ i < n/(2*w), WallView H E Ω n w (left 0 (2*w) i) V f K) :
    (n:ℝ)*log (w+1) ≤ (7+32*C^2)*n + 128*‖global n f g S‖^2 := by
  let L := max 0 (log ((w:ℝ)+1) - (7+32*C^2))
  have hL : 0 ≤ L := le_max_left _ _
  have hs' : (w:ℝ)^2 ≤ n := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ hk) hs
  have hloc (i) (hi : i < n/(2*w)) :
      (w:ℝ)*L/32 ≤ ‖residual V f (left 0 (2*w) i) (left 0 (2*w) i+2*w)‖^2 := by
    have hx := wall_price (view i hi) hK hc hs'
    unfold L
    rcases le_total 0 (log ((w:ℝ)+1) - (7+32*C^2)) with hlo|hhi
    · rw [max_eq_right hlo]; linarith
    · rw [max_eq_left hhi,mul_zero,zero_div]; exact sq_nonneg _
  have hglob := tiled_lower h hf hg S (n:=n) (a:=0) (d:=2*w) (M:=n/(2*w)) (by omega)
    (by rw [zero_add]; exact Nat.div_mul_le_self _ _) (by positivity) hloc
  have ht := mul_le_mul_of_nonneg_right (room_for_blocks hk hw hs) hL
  have hl : log ((w:ℝ)+1) - (7+32*C^2) ≤ L := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

theorem wall_spacing (h : separates V) (hf : ∀ i, f i ∈ V i) (hg : ∀ i, g i ∈ V i)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 64*S.card ≤ n)
    (hw : w = Nat.sqrt (n/S.card)) (hc : 0 ≤ C) (hK : closeToOne K w n C)
    (view : ∀ i < n/(2*w), WallView H E Ω n w (left 0 (2*w) i) V f K) :
    (n:ℝ)*(1+log ((n:ℝ)/S.card)) ≤ (15+64*C^2)*n + 256*‖global n f g S‖^2 := by
  have hr : 8 ≤ w := by
    rw [hw,Nat.le_sqrt',Nat.le_div_iff_mul_le hk]
    exact hn
  have hs : w^2*S.card ≤ n := by
    rw [hw,← Nat.le_div_iff_mul_le hk]
    exact Nat.sqrt_le' _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast hk
  have hmax : (n:ℝ)/S.card ≤ ((w:ℝ)+1)^2 := by
    rw [div_le_iff₀ hp]
    have ht := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_sqrt' (n/S.card))
    rw [hw]
    exact_mod_cast ht.le
  have hx := log_le_log (by positivity) hmax
  rw [log_pow] at hx
  push_cast at hx
  linarith [mul_le_mul_of_nonneg_left hx hn'.le, wall_lower h hf hg S hk hr hs hc hK view]

end
end PhotonicMesh.Pack
