module

public import ZigzagTransLocal
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}


structure Occupancy (V : Block n) (P : Finset (Block n)) (b : ℕ) : Prop where
  small : (b:ℝ) ≤ (n:ℝ)^(0.45:ℝ)
  bounds : ∀ U : Block n, U.card = b →
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => 1 ≤ internalCount U P σ),
      (2:ℝ)^internalCount U P σ) ≤ V.card.factorial * (n:ℝ)^(-0.9:ℝ) ∧
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => 2 ≤ internalCount U P σ ∧
      light U (rename σ.symm P) b), (2:ℝ)^internalCount U P σ) ≤
      V.card.factorial * (n:ℝ)^(-1.7:ℝ)

def rawMass (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (b : ℕ) : ℝ :=
  exp (mean V P H + overhead n b) * V.card.factorial

theorem charge_weight (w : Wide n) (p : Placement V P H b k) (o : Occupancy V P b)
    (s : Label n b) :
    weighted V P H (fun σ => chargeOne (rename σ.symm P) H s)
        ≤ rawMass V P H b * (n:ℝ)^(-0.9:ℝ) ∧
    weighted V P H (fun σ => chargeTwo (rename σ.symm P) H s)
        ≤ rawMass V P H b * (n:ℝ)^(-1.7:ℝ) := by
  have hu := (mem_powersetCard.mp s.property).2
  have sz : (s.val.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ) := by rw [hu]; exact o.small
  obtain ⟨ha,hb⟩ := o.bounds s.val hu
  unfold rawMass
  rw [mul_assoc,mul_assoc]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    have h := localized_upper w p sz (fun σ => trigger (rename σ.symm P) s) (fun _ _ h =>
      iff_of_eq (congrArg (fun T : ER.Edges n => 1 ≤ T.card) (patch_fixed p.part h)))
    refine le_trans h (le_of_eq ?_)
    congr 2
    ext σ
    rw [mem_filter,mem_filter]
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  have h := localized_upper w p sz (fun σ => difficult (rename σ.symm P) s) (fun _ _ h =>
    and_congr (iff_of_eq (congrArg (fun T : ER.Edges n => 2 ≤ T.card)
      (patch_fixed p.part h))) (fixed_light p.part h))
  refine le_trans h (le_of_eq ?_)
  congr 2
  ext σ
  rw [mem_filter,mem_filter]
  rfl

def costRate (Y : Finset (Label n b)) :=
  ((expected n b + dirt Y)*Cover.subtotal n b 2 0 + 2*dirt Y)*(n:ℝ)^(-0.9:ℝ) +
    expected n b*(n:ℝ)^(-1.7:ℝ)

theorem pay_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (Y : Finset (Label n b)) :
    ∑ s, payOne Y s ≤ (expected n b + dirt Y)*Cover.subtotal n b 2 0 + 2*dirt Y := by
  have h := rows g he Y univ
  have e := all_fair n b
  rw [sum_const,nsmul_eq_mul] at e
  rw [e] at h
  simp only [payOne,sum_add_distrib,← mul_sum]
  exact add_le_add h le_rfl
#print axioms charge_weight

end Response.Zigzag.Replica.FibreRepair.Transition
end
