module

public import SATTaggedFlow
@[expose] public section

/-! Round the coefficients of P(u + (1-u)z) down with Horner steps.
At every stage the old coefficient becomes the carry into the next
position; rounding the two summands separately would lose a unit. -/
namespace Response.SATSign.Tagged.Packing

def mixDown (S u p t : Nat) := (p*(S-u)+t*u)/S

def shiftStep (S u c p : Nat) : List Nat → List Nat
  | [] => [c+mixDown S u p 0]
  | t::T => (c+mixDown S u p t)::shiftStep S u 0 t T

def shift (S u : Nat) : List Nat → List Nat
  | [] => []
  | c::L => shiftStep S u c 0 (shift S u L)

theorem mixDown_le {S u : Nat} (hS : 0 < S) (hu : u ≤ S) (p t : Nat) :
    (mixDown S u p t:ℝ) ≤ (p:ℝ)*(1-(u:ℝ)/S)+(t:ℝ)*((u:ℝ)/S) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (p*(S-u)+t*u) S)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hu,Nat.cast_mul] at h
  unfold mixDown
  field_simp
  linarith only [h]

theorem shiftStep_length (S u c p : Nat) (T : List Nat) :
    (shiftStep S u c p T).length = T.length + 1 := by
  induction T generalizing c p with
  | nil => rfl
  | cons t T ih => rw [shiftStep,List.length_cons,List.length_cons,ih]

theorem shift_length (S u : Nat) (L : List Nat) : (shift S u L).length = L.length := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [shift,shiftStep_length,ih,List.length_cons]

theorem shiftStep_le {S u : Nat} (hS : 0 < S) (hu : u ≤ S) (c p : Nat)
    {x : ℝ} (hx : 0 ≤ x) (T : List Nat) :
    evalAt x (shiftStep S u c p T) ≤
      c + (p:ℝ)*(1-(u:ℝ)/S) + ((u:ℝ)/S+(1-(u:ℝ)/S)*x)*evalAt x T := by
  induction T generalizing c p with
  | nil =>
    simp only [shiftStep,evalAt,Nat.cast_add,mul_zero,add_zero]
    simpa only [Nat.cast_zero,zero_mul,add_zero] using
      add_le_add (le_refl (c:ℝ)) (mixDown_le hS hu p 0)
  | cons t T ih =>
    rw [shiftStep,evalAt,Nat.cast_add,evalAt]
    have hi := mul_le_mul_of_nonneg_left (ih 0 t) hx
    rw [Nat.cast_zero] at hi
    linarith only [hi,mixDown_le hS hu p t]

theorem shift_le {S u : Nat} (hS : 0 < S) (hu : u ≤ S)
    {x : ℝ} (hx : 0 ≤ x) (L : List Nat) :
    evalAt x (shift S u L) ≤ evalAt ((u:ℝ)/S+(1-(u:ℝ)/S)*x) L := by
  have hn := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (S:ℝ))).mpr (Nat.cast_le.mpr hu))
  induction L with
  | nil => exact le_rfl
  | cons c L ih =>
    rw [shift,evalAt]
    refine le_trans (shiftStep_le hS hu c 0 hx (shift S u L)) ?_
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (by positivity))

#print axioms shift_le
end Response.SATSign.Tagged.Packing