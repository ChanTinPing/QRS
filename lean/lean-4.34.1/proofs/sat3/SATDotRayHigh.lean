module

public import SATDotRayAvg
public import SATDotRayPrices
@[expose] public section

/-! Grouped boundary rows: the low groups use the same truncated
distribution; its one leftover bucket contains both the true tail and
the finite-precision losses. -/
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 700000

def pays (g r : ℕ) : ℕ := if group r = g then 1 else 0
def blockWord (a g : ℕ) := dot a (packetPrice (pays g) 98) 98
def highWord (a b : ℕ) :=
  (∑ g ∈ range 7, blockWord a g * tariff (costAt g) b) +
    tailWord a 98 * tariff last b

noncomputable section
def highFee (x y : ℕ → ℝ) :=
  (∑ r ∈ range 98, x r * incl (costAt (group r)) y) + (1-mass x 98) * incl last y

theorem bucket_bounds (g : ℕ) (hg : g ≤ 7) :
    Cheap 27 (costAt g) ∧ ∀ i < 26, costAt g 26 ≤ costAt g i := by
  have h : (List.range 8).all fun j => (List.range 27).all fun i =>
      decide (costAt j i ≤ 2*PC ∧ costAt j 26 ≤ costAt j i) := by decide +kernel
  have e (i) (hi : i < 27) := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h g (List.mem_range.mpr (by omega))) i
      (List.mem_range.mpr hi))
  exact ⟨fun i hi => (e i hi).1, fun i hi => (e i (by omega)).2⟩

theorem group_lt {i : ℕ} (hi : i < 98) : group i < 7 := by
  unfold group
  split_ifs <;> omega

variable {x y : ℕ → ℝ} {a b : ℕ} {e d : ℝ}

theorem bucket_sum (hx : Under x (dec a) 98 e) (u : ℕ → ℕ) :
    (∑ g ∈ range 7, blockWord a g*u g) =
      ∑ r ∈ range 98, digit M144 a r * u (group r) := by
  have hh (g : ℕ) : blockWord a g =
      ∑ r ∈ range 98, digit M144 a r * pays g r :=
    dot_spec hx (by decide) (by decide) (pays g)
      (by intro i _; unfold pays;split <;> decide +kernel)
  simp only [hh,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [pays, group_lt (mem_range.mp hi)]

theorem high_spec (hx : Under x (dec a) 98 e) (b : ℕ) :
    (highWord a b:ℝ)/K58^2 =
      (∑ r ∈ range 98, dec a r * des (tariff (costAt (group r)) b)) +
      (1-mass (dec a) 98) * des (tariff last b) := by
  rw [highWord,bucket_sum hx (fun g => tariff (costAt g) b),Nat.cast_add,add_div,
    Nat.cast_sum,sum_div,sq,←tail_spec hx (by decide) (by decide)]
  simp only [dec,des,Nat.cast_mul,div_mul_div_comm]

theorem price_range (hy : Under y (dec b) 26 d) (g : ℕ) (hg : g ≤ 7) :
    des (tariff (costAt g) b) ≤ 2 ∧ incl (costAt g) y ≤ 2 ∧
      incl (costAt g) y - des (tariff (costAt g) b) ≤ 2*d+3/K58 := by
  obtain ⟨hc,hm⟩ := bucket_bounds g hg
  have h := tariff_spec hc hy
  exact ⟨h.1.trans (incl_bound hc hm hy.nn hy.sub),
    incl_bound hc hm (fun i _ => hy.exactProb.nonneg i) (hy.exactProb.sub 26),h.2⟩

theorem high_upper (hx : Under x (dec a) 98 e) (hy : Under y (dec b) 26 d) :
    (highWord a b:ℝ)/K58^2 ≤ 4 := by
  rw [high_spec hx]
  have hh : (∑ r ∈ range 98, dec a r * des (tariff (costAt (group r)) b)) ≤
      mass (dec a) 98*2 := by
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (price_range hy _ (group_lt (mem_range.mp hi)).le).1 (dec_nn _ _)
  have ht := mul_le_mul_of_nonneg_left (price_range hy 7 (by decide)).1
    (sub_nonneg.mpr hx.sub)
  unfold last
  linarith only [hh,ht]

theorem high_loss (hx : Under x (dec a) 98 e) (hy : Under y (dec b) 26 d) :
    highFee x y - (highWord a b:ℝ)/K58^2 ≤ 2*e+2*d+3/K58 := by
  let err := 2*d+3/K58
  let p (i : ℕ) := incl (costAt (group i)) y
  let q (i : ℕ) := des (tariff (costAt (group i)) b)
  have hh : (∑ r ∈ range 98, x r*p r) - (∑ r ∈ range 98, dec a r*q r) ≤
      2*(mass x 98-mass (dec a) 98) + err*mass (dec a) 98 := by
    unfold mass
    rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    have lt := mem_range.mp hi
    have hp : p i ≤ 2 := (price_range hy _ (group_lt lt).le).2.1
    have hq : p i-q i ≤ err := (price_range hy _ (group_lt lt).le).2.2
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hx.below i lt)),
      mul_le_mul_of_nonneg_left hq (dec_nn a i)]
  have hm : mass (dec a) 98 ≤ mass x 98 :=
    sum_le_sum fun i hi => hx.below i (mem_range.mp hi)
  have hn : 0 ≤ incl last y := add_nonneg (by unfold cost; positivity)
    (charge_nn _ (fun i _ => hy.exactProb.nonneg i))
  have ht : incl last y - des (tariff last b) ≤ err := (price_range hy 7 (by decide)).2.2
  rw [highFee,high_spec hx]
  unfold p q err at hh
  unfold err at ht
  linarith only [hh, hx.loss, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx.sub),
    mul_le_mul_of_nonneg_right hm hn]

theorem high_average {s t : ℕ} (hs : s ≤ 97) (ht : t ≤ 26) :
    (∑ i, Arms.w i * highFee (actA i (s+1)) (actB i t)) ≤
      (((∑ i, armWord i * highWord (chainA i s) (chainB i t)) + 2^20*K58^2 : ℕ):ℝ)
         / K58^3 := by
  refine average (fun i => high_upper (leftBudget i hs) (rightBudget i ht)) ?_
  intro i
  have h := high_loss (leftBudget i hs) (rightBudget i ht)
  have hn : 0 ≤ 1/(K58:ℝ) := by positivity
  linarith only [h,hn]

#print axioms high_loss
#print axioms high_average
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov

