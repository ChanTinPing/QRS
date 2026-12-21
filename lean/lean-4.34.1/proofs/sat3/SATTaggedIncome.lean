module

public import SATTaggedPay
public import SATTaggedKnot
@[expose] public section

/-! Evaluate the dual prices in the true channel law. The factor D/Q in
the grid verifier is rounded down; positivity is needed before using it. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def face (Γ : ChannelLaw) (A B C : List Nat) (i : Nat) :=
  coeff A i * highBlueR rate Γ (i+1) 0 +
  coeff B i * taggedAmount rate Γ (i+1) - coeff C i * highBlueR rate Γ (i+1) 2

theorem face_nonneg {A B C : List Nat} {i : Nat} (Γ : ChannelLaw)
    (h : C.getD i 0 ≤ A.getD i 0) : 0 ≤ face Γ A B C i := by
  have ht : 0 ≤ taggedAmount rate Γ (i+1) :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (highBlueR_nonneg rate_pos.le Γ _ _)
  have h' : coeff C i ≤ coeff A i := Nat.cast_le.mpr h
  apply sub_nonneg.mpr
  exact le_trans (mul_le_mul h' (blue_anti Γ le_rfl (Nat.zero_le 2))
    (highBlueR_nonneg rate_pos.le Γ _ _) (by unfold coeff;positivity))
    (le_add_of_nonneg_right (mul_nonneg (by unfold coeff;positivity) ht))

theorem cont_eval (L : List Nat) : Continuous (fun u : Input => evalAt (1-u.1.val) L) := by
  induction L with
  | nil => simp only [evalAt];exact continuous_const
  | cons a L ih =>
    simp only [evalAt]
    have hx : Continuous (fun u : Input => u.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hu : Continuous (fun u : Input => 1-u.1.val) := continuous_const.sub hx
    exact continuous_const.add (hu.mul ih)

def line (S : Nat) (d : ℝ) (A B C K : List Nat) (i : Nat) (u : Input) :=
  (column A d S i + column B d S i * KernelVal S K (1-u.1.val) -
  column C d S i * (1-u.1.val)^2) * nodeWeight (i+1) (Real.sqrt u.2.val)

theorem cont_line (S : Nat) (d : ℝ) (A B C K : List Nat) (i : Nat) :
    Continuous (line S d A B C K i) := by
  have hh := cont_eval (0::K)
  unfold line nodeWeight KernelVal
  fun_prop

set_option maxHeartbeats 1200000 in
theorem line_eval {K : List Nat} (hk : matchKernel K = true) {S : Nat}
    (hs : S = 1000000000000) (Γ : ChannelLaw) (A B C : List Nat) (d : ℝ) (i : Nat) :
    rate * (∫ u, line S d A B C K i u ∂MidCut.law Γ) =
      d/↑S * face Γ A B C i := by
  let a (u : Input) := u.2.val*(1-u.2.val)^(i+1)
  let b (u : Input) := 1-u.1.val
  let k (u : Input) := KernelVal S K (1-u.1.val)
  have hk' : Continuous k := (cont_eval (0::K)).div_const _
  have he (u : Input) : line S d A B C K i u =
      column A d S i * a u + column B d S i * (a u * k u) - column C d S i * (a u * b u^2) := by
    unfold line nodeWeight a b k
    rw [Real.sq_sqrt u.2.property.1]
    ring
  have h₁ : rate * (∫ u, a u ∂MidCut.law Γ) = highBlueR rate Γ (i+1) 0 := by
    simp only [highBlueR,pow_zero,mul_one]
    rfl
  have h₂ : rate * (∫ u, a u*k u ∂MidCut.law Γ) = taggedAmount rate Γ (i+1) := by
    subst S
    simpa only [a,k,KernelVal,Nat.cast_ofNat] using kernel_eval hk Γ (i+1)
  have h₃ : rate * (∫ u, a u*b u^2 ∂MidCut.law Γ) = highBlueR rate Γ (i+1) 2 := rfl
  have ha : Continuous a := by unfold a;fun_prop
  have hb : Continuous b := by unfold b;fun_prop
  simp_rw [he]
  rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  simp only [integral_const_mul,face,column,←h₁,←h₂,←h₃]
  ring

#print axioms line_eval
end Response.SATSign.Tagged.Packing