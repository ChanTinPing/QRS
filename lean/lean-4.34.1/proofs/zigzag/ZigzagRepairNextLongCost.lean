module

public import ZigzagRepairNextMoved
public import ZigzagRepairNextAssembly
@[expose] public section

/-! Long contribution to the trial moment, averaged over both actual
placement sets with no assumptions of independence of their residues. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Witness

namespace Trial

variable {G : Graph n} {K g m : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

def farPairs (a d : Trial G b K room) (m : ℕ) (D : ℝ) (σ : a.Site) (τ : d.Site) :=
  Separated (a.blocksAt σ) (d.blocksAt τ) m D ∧
  (a.V.card:ℝ) ≤ 16*(↑(b-1):ℝ)*(Witness.shared (a.blocksAt σ) (d.blocksAt τ)).card

def closePairs (a d : Trial G b K room) (m : ℕ) (D : ℝ) (σ : a.Site) (τ : d.Site) :=
  Separated (a.blocksAt σ) (d.blocksAt τ) m D ∧
  16*(↑(b-1):ℝ)*(Witness.shared (a.blocksAt σ) (d.blocksAt τ)).card < a.V.card

theorem longCost_bound (a d : Trial G b K room)
    (p : Shape a.P (b-1) g) (q : Shape d.P (b-1) g) (w : SlotScale (b-1) m D)
    (pr : Profile a.P (b-1) upper) (wide : Wide (b-1:ℕ) (points a.P))
    (pv : ∀ A ∈ a.P, A ⊆ a.V) (qv : ∀ A ∈ d.P, A ⊆ d.V)
    (su : a.V.card = points a.P) (sv : d.V.card = points a.P)
    (eq : ∀ i, (classes a.P i).card = (classes d.P i).card) :
    a.longCost d (fun σ => univ.filter (a.farPairs d m D σ)) ≤
      largeBound a.P (b-1) 0 D (a.V \ d.V).card := by
  let Z := largeBound a.P (b-1) 0 D (a.V \ d.V).card
  have h (σ : a.Site) :
      (∑ τ ∈ univ.filter (a.farPairs d m D σ),
        (2:ℝ)^(internal (d.blocksAt τ) ∩ internal (a.blocksAt σ)).card) ≤ d.V.card.factorial * Z := by
    have left : a.V.card = points (a.blocksAt σ) := by rw [blocksAt,points_moved,su]
    have right : d.V.card = points (a.blocksAt σ) := by rw [blocksAt,points_moved,sv]
    have w' : Wide (b-1:ℕ) (points (a.blocksAt σ)) := by rw [blocksAt,points_moved]; exact wide
    have eq' : ∀ i, (classes (a.blocksAt σ) i).card = (classes d.P i).card := by
      intro i
      rw [blocksAt,classes_moved,rename_card,eq]
    have s := large_sum (H:=0) (p.moved σ.symm) q w (pr.moved σ.symm) w'
      (moved_sub pv σ.symm) qv left right eq' (univ.filter (a.farPairs d m D σ))
      (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => by rw [points_moved,←su]; exact (mem_filter.mp h).2.2)
      (fun _ => 1) (fun _ _ => by simp [surcharge])
    rw [bound_moved] at s
    simp only [one_mul] at s
    refine le_trans ?_ s
    exact le_of_eq (sum_congr rfl fun τ _ => by rw [inter_comm]; rfl)
  unfold longCost
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum (fun σ _ => h σ)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_coe]
  unfold Z
  ring

#print axioms longCost_bound
end Trial

end Response.Zigzag.Replica.FibreRepair
