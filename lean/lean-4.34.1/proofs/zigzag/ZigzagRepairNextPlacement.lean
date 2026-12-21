module

public import ZigzagRepairNextClipped
public import ZigzagRepairNextMoments
@[expose] public section

/-! Average a retained weight over placements before summing over
matching types. All pair estimates may be taken on different residues. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {G : Graph n} {K : ℕ} {room : Block n → Prop} {θ β ε : ℝ}

namespace Trial

abbrev V (a : Trial G b K room) := left a.T a.U
abbrev Site (a : Trial G b K room) := Equiv.Perm a.V
def blocksAt (a : Trial G b K room) (σ : a.Site) := rename σ.symm a.P

def retained (a : Trial G b K room) (θ β : ℝ) (keep : a.Site → Graph n → Prop) (X : Graph n) : ℝ :=
  (∑ σ, clipped (a.blocksAt σ) a.V (b-1) θ β (keep σ) X) / a.V.card.factorial

theorem retained_nn (a : Trial G b K room) (θ β : ℝ) (keep : a.Site → Graph n → Prop)
    (X : Graph n) : 0 ≤ a.retained θ β keep X :=
  div_nonneg (sum_nonneg fun _ _ => clipped_nonneg ..) (by positivity)

theorem retained_le (a : Trial G b K room) (ha : ∀ σ, a.w σ = patchWeight a.V (b-1) θ β)
    (keep : a.Site → Graph n → Prop) (X : Graph n) : a.retained θ β keep X ≤ a.density X := by
  unfold retained density
  rw [← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  rw [ha,← patchDensity_bias]
  exact clipped_le ..

theorem retained_first (a : Trial G b K room) (keep : a.Site → Graph n → Prop)
    (good : ∀ σ, 1-ε ≤ finiteMean (clipped (a.blocksAt σ) a.V (b-1) θ β (keep σ))) :
    1-ε ≤ finiteMean (a.retained θ β keep) := by
  have pos : 0 < (a.V.card.factorial:ℝ) := by positivity
  calc
    _ = (∑ _ : a.Site, (1-ε)) / a.V.card.factorial := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_coe,
        mul_div_cancel_left₀ _ pos.ne']
    _ ≤ (∑ σ, finiteMean (clipped (a.blocksAt σ) a.V (b-1) θ β (keep σ))) /
        a.V.card.factorial := div_le_div_of_nonneg_right (sum_le_sum fun σ _ => good σ) pos.le
    _ = _ := by
      simp only [finiteMean,retained,← sum_div]
      rw [sum_comm,div_right_comm]

theorem retained_second (a d : Trial G b K room) (θ β : ℝ)
    (A : a.Site → Graph n → Prop) (B : d.Site → Graph n → Prop) :
    finiteMean (fun X => a.retained θ β A X * d.retained θ β B X) =
      (∑ σ, ∑ τ, finiteMean (fun X =>
        clipped (a.blocksAt σ) a.V (b-1) θ β (A σ) X *
        clipped (d.blocksAt τ) d.V (b-1) θ β (B τ) X)) /
          ((a.V.card.factorial:ℝ) * d.V.card.factorial) := by
  simp only [finiteMean,retained,div_mul_div_comm,← sum_div,sum_mul,mul_sum]
  rw [div_right_comm,sum_comm]
  congr 2
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]

end Trial

#print axioms Trial.retained_second

end Response.Zigzag.Replica.FibreRepair
