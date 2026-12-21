module

public import ZigzagRepairNextSignals
@[expose] public section

/-! Small exchanges use a stronger vertex tilt. For larger exchanges
the unordered-list factorials supply the additional saving instead. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance
open Filter

def squareScale (n b m : ℕ) :=
  (16*(exp 1)^4) * (weight n b)^4 * ((2:ℝ)^b)^3 / ((2:ℝ)^b)^(m*2)

theorem scale_bound (n b m : ℕ) : (scale n b ((2:ℝ)^m))^2 ≤ squareScale n b m := by
  have hr : (rent b)^2 ≤ 4*(2:ℝ)^b := by
    unfold rent
    rw [←pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold scale squareScale
  rw [mul_pow _ (rent b),pow_right_comm (2:ℝ) m b,pow_add]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
  rw [pow_mul (2^b:ℝ)]
  ring

variable {u r : ℕ → ℕ} {a : ℝ}

theorem weight_rate (h : Peak u r a) : OrderAt u (fun i => weight (u i) (r i)) a := by
  have e := h.amount.add (Residue.shift h).amount h.large
  rwa [max_eq_left (by linarith : a-1 ≤ a)] at e

theorem scale_rate (h : Peak u r a) (m : ℕ) :
    OrderAt u (fun i => squareScale (u i) (r i) m) (4*a+6-4*m) := by
  have u' := (((OrderAt.fixed h.large (show 0 < 16*(exp 1)^4 by positivity)).mul
    ((weight_rate h).nat 4)).mul (h.dyadic.nat 3)).div (h.dyadic.nat (m*2))
  convert u' using 1
  · rfl
  push_cast
  ring

structure Scale (n b : ℕ) (z t : ℝ) : Prop where
  pos : 0 < z
  small : z ≤ 1/2
  cut : 0 < t
  room : 512*(↑(b+1):ℝ) ≤ n
  tiny : 256*(↑(b+1):ℝ)*t ≤ n
  low : squareScale n b 4 ≤ z^2
  high : squareScale n b 2 ≤ z^2*t^4

theorem scale_window (h : Peak u r a) (ha : a ≤ 4/3) :
    ∀ᶠ i in atTop, Scale (u i) (r i) ((u i:ℝ)^(-0.1:ℝ)) ((u i:ℝ)^(0.95:ℝ)) := by
  have N := OrderAt.base h.large
  have Z := N.power (-0.1)
  have T := N.power 0.95
  have B := (Residue.shift h).small
  filter_upwards [Z.pos,T.pos,Z.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1/2))
    h.large (by norm_num),
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 512)).mul B).smaller N h.large (by norm_num),
    (((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 256)).mul B).mul T).smaller N h.large (by norm_num),
    (scale_rate h 4).smaller (Z.nat 2) h.large (by norm_num; linarith),
    (scale_rate h 2).smaller ((Z.nat 2).mul (T.nat 4)) h.large (by norm_num; linarith)]
    with i p t a b c d e
  exact ⟨p,a.le,t,b.le,c.le,d.le,e.le⟩

#print axioms scale_window
end Distance

end Response.Zigzag.Replica.FibreRepair
