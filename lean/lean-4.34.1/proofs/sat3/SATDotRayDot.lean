module

public import SATDotRaySeed
@[expose] public section

/-! Charge a truncated distribution by a bounded nonnegative price.
The first floor is per price, the last one is per row, not per entry. -/
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000

def packetPrice (r : ℕ → ℕ) (n : ℕ) := write (fun i => r (n-1-i)) n

def dot (a b n : ℕ) := ((a*b) >>> (144*(n-1))) % M144

theorem dot_spec {a m : ℕ} {x : ℕ → ℝ} {e : ℝ} (hx : Under x (dec a) m e)
    (hm : 0 < m) (hm' : m ≤ 98) (r : ℕ → ℕ) (hr : ∀ i < m, r i ≤ 2*K58) :
    dot a (packetPrice r m) m = ∑ i ∈ range m, digit M144 a i * r i := by
  have he (i : ℕ) (hi : i < m) :
      digit M144 (packetPrice r m) i = r (m-1-i) := by
    exact write_digit _ _ _ (fun j hj => (hr _ (by omega)).trans_lt (by decide +kernel)) hi
  have hpow : (m-1+1)^2*(K58*(2*K58)) < M144 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show m-1+1 ≤ 98 by omega) 2)).trans_lt
      (by decide +kernel)
  have hq : dot a (packetPrice r m) m = digit M144 (a*packetPrice r m) (m-1) := by
    rw [dot,digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [hq,digit_product (by decide +kernel) _ hpow, Nat.sub_add_cancel hm]
  · refine sum_congr rfl ?_
    intro i hi
    have ht := mem_range.mp hi
    rw [he (m-1-i) (by omega), show m-1-(m-1-i)=i by omega]
  · intro j hj l hl
    rw [he l (by omega)]
    exact Nat.mul_le_mul (hx.word_bound j (by omega)) (hr _ (by omega))

def tailWord (a m : ℕ) := K58 - dot a (packetPrice (fun _ => 1) m) m

noncomputable section
def weighted (p x : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, p i*x i

variable {a m : ℕ} {x : ℕ → ℝ} {e : ℝ}
theorem tail_spec (hx : Under x (dec a) m e) (hm : 0 < m) (hm' : m ≤ 98) :
    des (tailWord a m) = 1 - mass (dec a) m := by
  have hp := K_pos
  rw [tailWord, dot_spec hx hm hm' _ (by intro _ _;decide +kernel)]
  simp only [mul_one,des,Nat.cast_sub hx.word_sum,Nat.cast_sum,mass,dec]
  rw [←sum_div, sub_div,div_self hp.ne']

theorem weighted_nn {p y : ℕ → ℝ} (hp : ∀ i < m, 0 ≤ p i) (hy : ∀ i < m, 0 ≤ y i) :
    0 ≤ weighted p y m :=
  sum_nonneg fun i hi => mul_nonneg (hp i (mem_range.mp hi)) (hy i (mem_range.mp hi))

theorem Under.weighted_loss (hx : Under x (dec a) m e)
    {p : ℕ → ℝ} (hp : ∀ i < m, p i ≤ 2)
    {q : ℕ → ℝ} (hq : ∀ i < m, p i - q i ≤ 1/K58) :
    weighted p x m - weighted q (dec a) m ≤ 2*e + 1/K58 := by
  have h : weighted p x m - weighted q (dec a) m ≤
      2*(mass x m-mass (dec a) m) + 1/K58*mass (dec a) m := by
    unfold weighted mass
    rw [← sum_sub_distrib, ←sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    have hh := mem_range.mp hi
    linarith only [mul_le_mul_of_nonneg_right (hp i hh) (sub_nonneg.mpr (hx.below i hh)),
      mul_le_mul_of_nonneg_right (hq i hh) (dec_nn a i)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hx.loss (by norm_num))
    (mul_le_of_le_one_right (by positivity) hx.sub))

theorem weighted_le {p q y : ℕ → ℝ} (hy : ∀ i < m, 0 ≤ y i)
    (hp : ∀ i < m, p i ≤ q i) : weighted p y m ≤ weighted q y m :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i (mem_range.mp hi)) (hy i (mem_range.mp hi))

theorem charged {p : ℕ → ℝ} (hx : Under x (dec a) m e) (hm : 0 < m) (hm' : m ≤ 98)
    (hp : ∀ i < m, p i ≤ 2) (r : ℕ → ℕ) (hr : ∀ i < m, Close (r i) (p i) 1) :
    let z := des (dot a (packetPrice r m) m / K58)
    z ≤ weighted p (dec a) m ∧ weighted p x m - z ≤ 2*e + 2/K58 := by
  have hc (i : ℕ) (hi : i < m) : r i ≤ 2*K58 := by
    have hh := (hr i hi).lo.trans (hp i hi)
    rw [des,div_le_iff₀ K_pos] at hh
    exact_mod_cast hh
  let z := dot a (packetPrice r m) m
  have hz : (z:ℝ)/K58^2 = weighted (fun i => des (r i)) (dec a) m := by
    rw [show z = ∑ i ∈ range m, digit M144 a i * r i from dot_spec hx hm hm' r hc,Nat.cast_sum,sum_div]
    refine sum_congr rfl ?_
    intro i _
    change ((digit M144 a i * r i : ℕ):ℝ)/K58^2 = des (r i) * dec a i
    rw [des,dec,div_mul_div_comm,Nat.cast_mul,sq,mul_comm (digit M144 a i:ℝ)]
  have h := norm_floor z
  rw [hz] at h
  have hl := hx.weighted_loss hp (q:=fun i => des (r i)) (fun i hi => (hr i hi).hi)
  refine ⟨h.1.trans (weighted_le (fun i _ => dec_nn a i) (fun i hi => (hr i hi).lo)),?_⟩
  change weighted p x m - ((z/K58:ℕ):ℝ)/K58 ≤ _
  linarith only [h.2,hl]
#print axioms dot_spec
#print axioms tail_spec
#print axioms charged
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov

