module

public import ZigzagRepairNextLambdaSite
@[expose] public section

/-! Both placements are sampled from their actual conditional site laws. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

set_option maxHeartbeats 850000 in
theorem long_trial (Z : Finset (Label n (c+1))) (a d : Trial G (c+1) K room)
    (ht : 3*tolerance n ≤ 1/2) (hd : Discrepancy Z d.V d.P)
    (ha : Supports Z a.V a.P) (hs : Supports Z d.V d.P)
    (p : Shape a.P c g) (q : Shape d.P c g) (w : SlotScale c m D)
    (pr : Profile a.P c upper) (wide : Witness.Wide c (points a.P))
    (pv : ∀ A ∈ a.P, A ⊆ a.V) (qv : ∀ A ∈ d.P, A ⊆ d.V)
    (su : a.V.card = points a.P) (sv : d.V.card = points a.P)
    (eq : ∀ i, (classes a.P i).card = (classes d.P i).card)
    (F : a.Site → d.Site → ℝ)
    (bound : ∀ σ ∈ sites Z a.V a.P, ∀ τ ∈ sites Z d.V d.P, a.farPairs d m D σ τ →
      F σ τ ≤ (2:ℝ)^((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)) \ Zigzag.holes Z).card *
        exp ((internal d.P).card*Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ))) :
    (∑ σ ∈ sites Z a.V a.P, siteMass Z a.P σ *
      ∑ τ ∈ sites Z d.V d.P, siteMass Z d.P τ * (if a.farPairs d m D σ τ then F σ τ else 0)) ≤
      2*exp (2*(n:ℝ)^(0.21:ℝ))*largeBound a.P c (holeLimit n) D (a.V \ d.V).card := by
  let B := 2*exp (2*(n:ℝ)^(0.21:ℝ))*largeBound a.P c (holeLimit n) D (a.V \ d.V).card
  refine le_trans (b:=∑ σ ∈ sites Z a.V a.P, siteMass Z a.P σ * B) (sum_le_sum ?_) ?_
  · intro σ hσ
    have left : a.V.card = points (a.blocksAt σ) := by rw [Trial.blocksAt,points_moved,su]
    have right : d.V.card = points (a.blocksAt σ) := by rw [Trial.blocksAt,points_moved,sv]
    have w' : Witness.Wide c (points (a.blocksAt σ)) := by rw [Trial.blocksAt,points_moved]; exact wide
    have eq' : ∀ i, (classes (a.blocksAt σ) i).card = (classes d.P i).card := by
      intro i
      rw [Trial.blocksAt,classes_moved,rename_card,eq]
    have r := long_site Z (a.blocksAt σ) d.P a.V d.V d.partition ht hd hs
      (p.moved σ.symm) q w (pr.moved σ.symm) w' (moved_sub pv σ.symm) qv left right eq'
      (a.farPairs d m D σ) (fun _ h => h.1)
      (fun _ h => by rw [← left]; exact h.2) (F σ) (bound σ hσ)
    rw [Trial.blocksAt,bound_moved] at r
    exact mul_le_mul_of_nonneg_left r (siteMass_nn _ _ _)
  rw [←sum_mul,ha.prob ht,one_mul]

#print axioms long_trial
end Transition

end Response.Zigzag.Replica.FibreRepair
