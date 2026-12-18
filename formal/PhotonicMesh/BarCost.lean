import PhotonicMesh.WallWindow
/-! An unconditional charge for bars. The soft cutoff d is used on both
axes of the Russell pyramid. This retains log(n/d), rather than log n. -/
namespace PhotonicMesh.Predict
noncomputable section
open Real Finset PhotonicMesh.Bridge

def inv (d t : ℕ) : ℝ := 1 / ((d:ℝ)+t+1)
def side (n d t : ℕ) := inv d t + inv d (n-1-t)
def A (n d : ℕ) : ℝ := 1 + log (((n:ℝ)+d)/d)

lemma side_pos (n d t : ℕ) : 0 ≤ side n d t := by unfold side inv; positivity

lemma harmonic_tail (n d : ℕ) (hd : 0 < d) :
    ∑ t ∈ range n, inv d t ≤ A n d := by
  have he : (harmonic (d+n):ℝ) = harmonic d + ∑ t ∈ range n, inv d t := by
    rw [harmonic, sum_range_add]
    simp [harmonic,inv,one_div,add_assoc]
  have h := harmonic_le_one_add_log (d+n)
  have hl := log_add_one_le_harmonic d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold A
  rw [log_div (by positivity) hd'.ne',add_comm (n:ℝ)]
  push_cast at h hl
  linarith [log_le_log hd' (by linarith : (d:ℝ) ≤ d+1)]

lemma side_sum (n d : ℕ) (hd : 0 < d) :
    ∑ t ∈ range n, side n d t ≤ 2*A n d := by
  unfold side
  rw [sum_add_distrib,sum_range_reflect]
  linarith [harmonic_tail n d hd]

lemma charge {n d c p : ℕ} (hp : d ≤ p) (hp' : d ≤ n-1-p)
    (hc : d ≤ c) (hc' : d ≤ n-1-c) :
    2/(1+(clementsK n p c:ℝ)) ≤ 4*(side n d p + side n d c) := by
  let K := clementsK n p c
  have bound (t : ℕ) (ht : d ≤ t) (hu : t ≤ K) :
      2/(1+(K:ℝ)) ≤ 4*inv d t := by
    have hb : d+t+1 ≤ 2*(1+K) := by omega
    have hb' : (d:ℝ)+t+1 ≤ 2*(1+(K:ℝ)) := by exact_mod_cast hb
    unfold inv
    field_simp
    linarith
  have hn (t : ℕ) : 0 ≤ inv d t := by unfold inv; positivity
  have h : p ≤ K ∨ n-1-p ≤ K ∨ c ≤ K ∨ n-1-c ≤ K := by
    unfold K clementsK; omega
  change 2/(1+(K:ℝ)) ≤ _
  unfold side
  have h1 := hn p
  have h2 := hn (n-1-p)
  have h3 := hn c
  have h4 := hn (n-1-c)
  rcases h with h|h|h|h
  · linarith [bound p hp h]
  · linarith [bound _ hp' h]
  · linarith [bound _ hc h]
  · linarith [bound _ hc' h]

def bars (n d c : ℕ) :=
  ∑ p ∈ range n, if d ≤ p ∧ d ≤ n-1-p then 2/(1+(clementsK n p c:ℝ)) else 0

lemma column_bound {n d c : ℕ} (hd : 0 < d) (hc : d ≤ c) (hc' : d ≤ n-1-c) :
    bars n d c ≤ 8*A n d + 4*n*side n d c := by
  have h := side_sum n d hd
  refine le_trans (b:=∑ p ∈ range n, 4*(side n d p + side n d c)) ?_ ?_
  · apply sum_le_sum
    intro p _
    split
    next ht => exact charge ht.1 ht.2 hc hc'
    exact mul_nonneg (by norm_num) (add_nonneg (side_pos ..) (side_pos ..))
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith

def bill (n d t : ℕ) : ℝ := 8 + 8*A n d + 4*n*side n d t
lemma A_pos {n d : ℕ} (hd : 0 < d) : 0 ≤ A n d := by
  unfold A
  have : 1 ≤ ((n:ℝ)+d)/d := by rw [one_le_div (by positivity)]; simp
  linarith [log_nonneg this]

lemma bill_sum (n d : ℕ) (hd : 0 < d) :
    ∑ t ∈ range n, bill n d t ≤ (n:ℝ)*(8+16*A n d) := by
  simp only [bill,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (side_sum n d hd) (Nat.cast_nonneg (α:=ℝ) n)]

end
end PhotonicMesh.Predict
