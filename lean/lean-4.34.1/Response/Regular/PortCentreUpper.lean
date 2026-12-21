module

public import Response.Regular.CountTransfer
public import Response.Regular.FineBalance
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem port_centre_upper (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (c : Coupling p ν) (hz : 0 < Z p (Fintype.card C) (d+1))
    (fine : FineBalance (Fintype.card C) d p)
    (er : ∀ i, ∑ j, out H (i,j) = portMass p i)
    (ec : ∀ i, ∑ j, out H (j,i) = portMass p i)
    (a : Labels C) :
    out H a ≤ fiber centres ν a + (1/10^15)/(Fintype.card C:ℝ) := by
  have k := fine.large
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  let f := fun i : GoodWord C (d+1) => if signal i.val = none then (1:ℝ) else 0
  have ctr : (∑ x, ν x * wildCount (centres x)) =
      2*(Y p (Fintype.card C) (d+1)/Z p (Fintype.card C) (d+1)) := by
    change (∑ x, ν x * (f x.1 + f x.2)) = _
    simp only [mul_add,Finset.sum_add_distrib]
    rw [(c f).1,(c f).2,← two_mul]
    unfold f
    rw [signal_weight hz,plantedLetter,centreHard,mul_div_cancel₀ _ h.ne']
    ring
  have port : (∑ b, out H b * wildCount b) =
      2*((1-Fintype.card C*p)/q p (Fintype.card C)) := by
    have left : (∑ b, out H b*(if b.1 = none then 1 else 0)) = ∑ j, out H (none,j) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp
    have right : (∑ b, out H b*(if b.2 = none then 1 else 0)) = ∑ i, out H (i,none) := by
      rw [Fintype.sum_prod_type]
      simp
    simp only [wildCount,mul_add,Finset.sum_add_distrib]
    rw [left,right,er,ec]
    simp [portMass,plantedLetter,rowScale,two_mul]
  have w := count_transfer law pos a
  rw [ctr,port] at w
  have b := fine.wild
  have y := fine.centre
  rw [le_div_iff₀ h] at b
  rw [div_le_iff₀ h] at y
  rw [← sub_le_iff_le_add',le_div_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right w h.le,b,y]

end Response.Regular
