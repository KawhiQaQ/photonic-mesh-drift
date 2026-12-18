import PhotonicMesh.BoundaryTransport

/-! Standard Clements external phase, measured at the outgoing cut.
The rail argument d is distance from the bottom, starting at zero. -/
namespace PhotonicMesh.Upper
open Finset

def ramp (d : ℕ) : ℚ := d + ((d % 2 : ℕ) : ℚ)
def potential (t d : ℕ) : ℚ := d + (((d+t)%2 : ℕ) : ℚ)
def bottom (t d : ℕ) : ℚ := if t%2 = 0 ∧ d = 0 then 1 else 0

/-- Active pairs run from the low-distance rail to its successor.
The two outer rails are bypasses in even columns. -/
def legal (n t d e : ℕ) :=
  (t%2 = 0 ∧ (d = 0 ∨ d = n-1) ∧ e = d) ∨
  ∃ p, p+1 < n ∧ (p+t)%2 = 1 ∧ (d = p ∨ d = p+1) ∧ (e = p ∨ e = p+1)

-- In distance coordinates the upper output has even d+t.
def reward (t e : ℕ) : ℚ := if (e+t)%2 = 0 ∧ e ≠ 0 then 1 else 0

theorem step {m t d e : ℕ} (hm : 0 < m) (h : legal (2*m) t d e) :
    reward t e = 1/2 + (potential (t+1) e - potential t d)/2 - bottom t d := by
  unfold reward potential bottom
  rcases h with ⟨ht,hd,rfl⟩ | ⟨p,hp,ht,hd,he⟩
  · rcases hd with rfl|rfl
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),show (0+(t+1))%2 = 1 by omega,
          show (0+t)%2 = 0 by omega]
      norm_num
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),show (2*m-1+(t+1))%2 = 0 by omega,
          show (2*m-1+t)%2 = 1 by omega]
      push_cast
      ring
  · rcases hd with hd|hd <;> rcases he with he|he <;> subst d <;> subst e <;>
      simp only [show ¬(t%2 = 0 ∧ p = 0) by omega, show ¬(t%2 = 0 ∧ p+1 = 0) by omega, ↓reduceIte] <;>
      simp [show (p+(t+1))%2 = 0 by omega,show (p+1+(t+1))%2 = 1 by omega,
        show (p+1+t)%2 = 0 by omega, ht] <;> ring

theorem path {m : ℕ} (hm : 0 < m) (x : ℕ → ℕ)
    (h : ∀ t < 2*m, legal (2*m) t (x t) (x (t+1))) :
    (∑ t ∈ range (2*m), reward t (x (t+1))) =
      m + (ramp (x (2*m)) - ramp (x 0))/2 - ∑ r ∈ range m, bottom (2*r) (x (2*r)) := by
  have hb (k : ℕ) : (∑ t ∈ range (2*k), bottom t (x t)) =
      ∑ r ∈ range k, bottom (2*r) (x (2*r)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      simp [bottom]
  rw [sum_congr rfl (fun t ht => step hm (h t (mem_range.mp ht))), sum_sub_distrib,
    sum_add_distrib, ← sum_div, ← sum_div, sum_range_sub (fun t => potential t (x t)), hb]
  simp [potential, ramp, show (x (2*m)+2*m)%2 = x (2*m)%2 by omega]

def len (a i : ℕ) := 2*i+1+a
def cap (a i d : ℕ) : ℚ := if d < len a i then 1 / (len a i : ℚ) else 0
def profile (a m d : ℕ) : ℚ := ∑ i ∈ range m, cap a i d
def dot (n : ℕ) (x y : ℕ → ℚ) := ∑ i ∈ range n, x i * y i

theorem ramp_moments (m : ℕ) :
    (∑ d ∈ range (2*m), ramp d) = 2*(m:ℚ)^2 ∧
    (∑ d ∈ range (2*m), ramp d ^2) = (8*(m:ℚ)^3 + 4*m)/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have he : ramp (2*m) = 2*(m:ℚ) := by simp [ramp]
    have ho : ramp (2*m+1) = 2*(m:ℚ)+2 := by
      unfold ramp
      rw [show (2*m+1)%2 = 1 by omega]
      push_cast; ring
    simp only [Nat.mul_succ, sum_range_succ, ih.1, ih.2, he, ho]
    push_cast; constructor <;> ring

private lemma short {n l : ℕ} (h : l ≤ n) (f : ℕ → ℚ) :
    (∑ i ∈ range n, if i < l then f i else 0) = ∑ i ∈ range l, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

lemma cap_test {n a i : ℕ} (h : len a i ≤ n) (v : ℕ → ℚ) :
    dot n (cap a i) v = (∑ d ∈ range (len a i), v d) / (len a i : ℚ) := by
  unfold dot cap
  simp only [ite_mul,zero_mul, one_div,← mul_sum, short h (fun d => (len a i : ℚ)⁻¹ * v d)]
  rw [div_eq_inv_mul]

lemma cap_overlap {n a i j : ℕ} (h : len a i ≤ n) (hij : i ≤ j) :
    dot n (cap a i) (cap a j) = 1 / (len a j : ℚ) := by
  rw [cap_test h]
  have h' : ∀ d ∈ range (len a i), cap a j d = 1 / (len a j : ℚ) := by
    intro d hd
    simp only [cap, len]
    simp only [mem_range,len] at hd
    exact ite_eq_left (by omega)
  rw [sum_congr rfl h',sum_const, card_range,nsmul_eq_mul]
  have hn : (len a i : ℚ) ≠ 0 := by unfold len; positivity
  field_simp

lemma profile_energy {n a m : ℕ} (h : ∀ i < m, len a i ≤ n) :
    dot n (profile a m) (profile a m) = ∑ i ∈ range m, (2*(i:ℚ)+1) / len a i := by
  induction m with
  | zero => simp [dot,profile]
  | succ m ih =>
    have hc := h m (by omega)
    have ho : dot n (profile a m) (cap a m) = m * (1 / (len a m : ℚ)) := by
      unfold dot profile
      simp_rw [sum_mul]
      rw [sum_comm]
      have aux (i : ℕ) (hi : i ∈ range m) :
          (∑ d ∈ range n, cap a i d * cap a m d) = 1 / (len a m : ℚ) :=
        cap_overlap (h i (by simp only [mem_range] at hi; omega)) (mem_range.mp hi).le
      rw [sum_congr rfl aux,sum_const,card_range,nsmul_eq_mul]
    have hs : dot n (profile a (m+1)) (profile a (m+1)) =
        dot n (profile a m) (profile a m) + 2 * dot n (profile a m) (cap a m) +
        dot n (cap a m) (cap a m) := by
      unfold dot
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      simp only [profile,sum_range_succ]
      ring
    rw [hs, ih (fun i hi => h i (by omega)),ho,cap_overlap hc le_rfl,sum_range_succ]
    ring

theorem endpoint_norms (m : ℕ) :
    dot (2*m) (profile 0 m) (profile 0 m) = m ∧
    dot (2*m) (profile 1 m) (profile 1 m) = m - harm m / 2 := by
  rw [profile_energy (by unfold len; intros; omega), profile_energy (by unfold len; intros; omega)]
  induction m with
  | zero => simp [harm_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ,ih.1,ih.2,harm_succ]
    simp only [len]
    push_cast
    constructor <;> field_simp <;> ring

lemma cap_mean {a m : ℕ} (ha : a ≤ 1) :
    (∑ d ∈ range (2*m), profile a m d) = m := by
  unfold profile
  rw [sum_comm]
  have aux (i : ℕ) (hi : i ∈ range m) : (∑ d ∈ range (2*m), cap a i d) = 1 := by
    have hl : len a i ≤ 2*m := by unfold len; simp only [mem_range] at hi; omega
    have h := cap_test hl (fun _ => 1)
    have hp : (len a i : ℚ) ≠ 0 := by unfold len; positivity
    simpa [dot,hp] using h
  rw [sum_congr rfl aux]
  simp

theorem ramp_cross (m : ℕ) :
    dot (2*m) (profile 1 m) ramp - dot (2*m) (profile 0 m) ramp =
    (m:ℚ)/2 + oddHarm m/2 := by
  have expand (a : ℕ) (ha : a ≤ 1) :
      dot (2*m) (profile a m) ramp = ∑ i ∈ range m,
        (∑ d ∈ range (len a i), ramp d) / (len a i : ℚ) := by
    unfold dot profile
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => cap_test ?_ _
    simp only [mem_range] at hi
    unfold len; omega
  rw [expand 1 le_rfl, expand 0 (by decide), ← sum_sub_distrib]
  have aux (i : ℕ) :
      (∑ d ∈ range (len 1 i), ramp d) / (len 1 i : ℚ) -
      (∑ d ∈ range (len 0 i), ramp d) / (len 0 i : ℚ) =
      1/2 + 1/(2*(i:ℚ)+1)/2 := by
    rw [show len 1 i = 2*(i+1) by unfold len; omega,
        show len 0 i = 2*i+1 by rfl, (ramp_moments _).1,sum_range_succ,
        (ramp_moments _).1,show ramp (2*i) = 2*(i:ℚ) by simp [ramp]]
    push_cast; field_simp; ring
  simp_rw [aux]
  clear expand
  induction m with
  | zero => simp [oddHarm_zero]
  | succ m ih =>
    rw [sum_range_succ,ih,oddHarm_succ]
    push_cast; ring

/-- Loss on the bottom-visit count after subtracting a constant 1/2 and
zero-sum endpoint profiles u,v. The two projected terms are evaluated by
their nested suffix densities. -/
def residual (m : ℕ) (u v : ℕ → ℚ) : ℚ :=
  2 * wallEnergy m + (m:ℚ)/2 +
  dot (2*m) u u + dot (2*m) v v -
  2 * (dot (2*m) (profile 0 m) u + dot (2*m) (profile 1 m) v)

def shift (m d : ℕ) : ℚ := (ramp d - m)/2
def fitted (a m d : ℕ) : ℚ := profile a m d - 1/2

theorem uncorrected (m : ℕ) :
    residual m (fun d => -shift m d) (shift m) =
    (m:ℚ)^3/3 - 7*m/3 + (2*m+1/2)*oddHarm m := by
  have h := ramp_moments m
  have hs : dot (2*m) (shift m) (shift m) = (m:ℚ)^3/6 + m/3 := by
    unfold dot shift
    simp_rw [show ∀ r : ℚ, (r-m)/2*((r-m)/2) =
      r^2/4 - (m:ℚ)/2*r + (m:ℚ)^2/4 by intro r; ring]
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,h.1,h.2,sum_const,card_range,
      nsmul_eq_mul]
    push_cast; ring
  have hp (a : ℕ) (ha : a ≤ 1) :
      dot (2*m) (profile a m) (shift m) =
      (dot (2*m) (profile a m) ramp - m*(m:ℚ))/2 := by
    unfold dot shift
    simp_rw [← mul_div_assoc,mul_sub]
    rw [← sum_div,sum_sub_distrib,← sum_mul,cap_mean ha]
  have hn (p : ℕ → ℚ) :
      dot (2*m) p (fun d => -shift m d) = -dot (2*m) p (shift m) := by
    simp [dot,mul_neg]
  have hd : dot (2*m) (fun d => -shift m d) (fun d => -shift m d) =
      dot (2*m) (shift m) (shift m) := by simp [dot]
  rw [residual,hd,hs,hn,hp 0 (by decide),hp 1 le_rfl,wallEnergy_closed]
  linarith [ramp_cross m]

theorem optimal_ports (m : ℕ) (u v : ℕ → ℚ) :
    residual m u v - ((2*(m:ℚ)+1)*oddHarm m - 7*m/2 + harm m/2) =
      (∑ d ∈ range (2*m), (u d - fitted 0 m d)^2) +
      (∑ d ∈ range (2*m), (v d - fitted 1 m d)^2) -
      (∑ d ∈ range (2*m), u d) - (∑ d ∈ range (2*m), v d) := by
  have hx (a : ℕ) (ha : a ≤ 1) (w : ℕ → ℚ) :
      (∑ d ∈ range (2*m), (w d - fitted a m d)^2) =
      dot (2*m) w w - 2*dot (2*m) (profile a m) w +
      dot (2*m) (profile a m) (profile a m) +
      (∑ d ∈ range (2*m), w d) - m + (m:ℚ)/2 := by
    have hc : (∑ _d ∈ range (2*m), (1:ℚ)/4) = (m:ℚ)/2 := by
      rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
    unfold dot
    rw [← hc,← cap_mean (m:=m) ha, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold fitted; ring
  rw [hx 0 (by decide), hx 1 le_rfl,(endpoint_norms _).1,(endpoint_norms _).2,
    residual,wallEnergy_closed]
  ring

theorem minimum (m : ℕ) :
    residual m (fitted 0 m) (fitted 1 m) =
       (2*(m:ℚ)+1)*oddHarm m - 7*m/2 + harm m/2 ∧
    ∀ u v : ℕ → ℚ, (∑ d ∈ range (2*m), u d) = 0 →
      (∑ d ∈ range (2*m), v d) = 0 →
      residual m (fitted 0 m) (fitted 1 m) ≤ residual m u v := by
  have h (a : ℕ) (ha : a ≤ 1) : (∑ d ∈ range (2*m), fitted a m d) = 0 := by
    unfold fitted
    rw [sum_sub_distrib,cap_mean ha,sum_const,card_range,nsmul_eq_mul]
    push_cast; ring
  have he := optimal_ports m (fitted 0 m) (fitted 1 m)
  simp only [h 0 (by decide),h 1 le_rfl,sub_self,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,add_zero] at he
  refine ⟨sub_eq_zero.mp he,fun u v hu hv => ?_⟩
  rw [sub_eq_zero.mp he,← sub_nonneg,optimal_ports,hu,hv,sub_zero,sub_zero]
  positivity

end PhotonicMesh.Upper
