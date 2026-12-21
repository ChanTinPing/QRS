module

public import SATTaggedKnot
@[expose] public section

/-! Each endpoint pays the same increase in the envelope price.
The two endpoint slacks may be signed. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing

def fee (N S m feeU feeK i j h k pos neg t : Nat) : Bool :=
  let n := N*N
  let r := j*j-i*i
  let c := 8*n*n*S
  decide (pos*c + 2*n*S*(h-k)*r + (feeU*S+feeK*m)*r*r ≤ (neg+t)*c)

set_option maxHeartbeats 1200000 in
theorem fee_sound {N S m p q i j h k pos neg t : Nat}
    (hN : 0 < N) (hS : 0 < S) (hij : i ≤ j)
    (hf : fee N S m p q i j h k pos neg t = true) :
    let x := (i:ℝ)/N
    let y := (j:ℝ)/N
    let H := (p:ℝ)/S+(q:ℝ)/S*((m:ℝ)/S);
    -(t:ℝ)/S + max ((h:ℝ)/S-(k:ℝ)/S) 0 * (y^2-x^2)/4 +
      H*(y^2-x^2)^2/8 ≤ -allowance S pos neg := by
  dsimp only
  have hd : ((j:ℝ)/N)^2-((i:ℝ)/N)^2 = ((j*j-i*i:Nat):ℝ)/(N:ℝ)^2 := by
    rw [Nat.cast_sub (Nat.mul_le_mul hij hij)]
    push_cast
    ring
  have he : max ((h:ℝ)/S-(k:ℝ)/S) 0 = ((h-k:Nat):ℝ)/S := by
    rw [← sub_div]
    rcases le_total h k with h'|h'
    · rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,zero_div]
      exact max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Nat.cast_le.mpr h')) (by positivity))
    rw [Nat.cast_sub h']
    exact max_eq_left (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h')) (by positivity))
  rw [hd,he,allowance]
  simp only [fee,decide_eq_true_eq] at hf
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hf
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₁
  field_simp
  linarith only [h₁]

#print axioms fee_sound
end Response.SATSign.Tagged.Packing
