module

public import Response.Regular.SignedCharge
public import Response.Regular.GradientCrude
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

theorem shift_total (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (norm : ∑ b, letterBase p a b*T a b = 1) : ∑ b, rowShift p T a b = 0 := by
  simp only [rowShift,mul_sub,mul_one,Finset.sum_sub_distrib,tensor_unit hp hq]
  exact sub_eq_zero.mpr norm

theorem ratio_on_alternatives (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a b : Option C) (h : b ∈ alternatives a) :
    kernel (q p (Fintype.card C)) p a b * portMass p b =
      (rowScale p a)⁻¹ * (kernel (q p (Fintype.card C)) p none b * portMass p b) := by
  have e : allowed a b := by
    have k := (Finset.mem_erase.mp h).1
    cases a
    · exact trivial
    · exact k
  rw [kernel_weight hp hq,kernel_weight hp hq,ite_eq_left e,ite_eq_left
    (show allowed none b by trivial),show rowScale p (none : Option C) = 1 from rfl,div_one]
  ring

theorem slot_base_factor (p : ℝ) (a b : Labels C) :
    letterBase p a b =
      (kernel (q p (Fintype.card C)) p a.1 b.1 * portMass p b.1) *
      (kernel (q p (Fintype.card C)) p a.2 b.2 * portMass p b.2) := by
  unfold letterBase pairPort tensor
  ring

theorem switch_left_line (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (i j : Option C) (hi : i ∈ alternatives a.1) :
    slotShift p T a (i,j) true false =
      (rowScale p a.1)⁻¹ * rowShift p T (none,a.2) (i,j) := by
  change letterBase p a (i,j) * (T (none,a.2) (i,j) - 1) =
    (rowScale p a.1)⁻¹ * (letterBase p (none,a.2) (i,j) * (T (none,a.2) (i,j) - 1))
  rw [slot_base_factor,slot_base_factor]
  dsimp only
  rw [ratio_on_alternatives hp hq _ _ hi]
  ring

theorem switch_right_line (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (i j : Option C) (hj : j ∈ alternatives a.2) :
    slotShift p T a (i,j) false true =
      (rowScale p a.2)⁻¹ * rowShift p T (a.1,none) (i,j) := by
  change letterBase p a (i,j) * (T (a.1,none) (i,j) - 1) =
    (rowScale p a.2)⁻¹ * (letterBase p (a.1,none) (i,j) * (T (a.1,none) (i,j) - 1))
  rw [slot_base_factor,slot_base_factor]
  dsimp only
  rw [ratio_on_alternatives hp hq _ _ hj]
  ring

end Response.Regular
