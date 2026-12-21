module

public import ZigzagRepairNextLongCost
@[expose] public section

/-! The two trial masks exhaust all surviving pairs and the first
mask meets both sparse hypotheses. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Witness

namespace Trial

variable {G : Graph n} {K g m L : ℕ} {room : Block n → Prop} {D : ℝ}

theorem masks (a d : Trial G b K room)
    (p : Shape a.P (b-1) g) (q : Shape d.P (b-1) g) (w : SlotScale (b-1) m D)
    (A : a.Site → Graph n → Prop) (B : d.Site → Graph n → Prop) :
    a.compatible d
      (fun σ X => A σ X ∧ Witness.Good (a.blocksAt σ) (b-1) g m D X)
      (fun τ X => B τ X ∧ Witness.Good (d.blocksAt τ) (b-1) g m D X)
      (fun σ => univ.filter (a.closePairs d m D σ))
      (fun σ => univ.filter (a.farPairs d m D σ)) := by
  intro σ τ X ha hd ea ed
  have sep := (full_screen ha.2).separated (full_screen hd.2) (p.moved σ.symm)
    (q.moved τ.symm) w.mpos (fun _ _ => trivial) (fun _ _ => trivial) ea ed
  simp only [mem_filter,mem_univ,true_and,closePairs,farPairs]
  exact or_iff_not_imp_left.mpr fun h => ⟨sep,not_lt.mp fun t => h ⟨sep,t⟩⟩

theorem close_sparse (a d : Trial G b K room)
    (p : Shape a.P (b-1) g) (q : Shape d.P (b-1) g) (w : SlotScale (b-1) m D)
    (cut : a.V.card/(16*(↑(b-1):ℝ)) + 2*D^5*(↑(b-1):ℝ) ≤ L)
    (σ : a.Site) (τ : d.Site) (s : a.closePairs d m D σ τ) :
    sparseSide d.V (a.blocksAt σ) d.P (b-1) L τ ∧
    sparseSide a.V (d.blocksAt τ) a.P (b-1) L σ := by
  have small : 5*m ≤ 4*(b-1) := by have := w.short; omega
  have pos : 0 < b-1 := by have := w.short; have := w.mpos; omega
  have h : ((Witness.shared (a.blocksAt σ) (d.blocksAt τ)).card:ℝ) ≤ a.V.card/(16*(↑(b-1):ℝ)) :=
    ((lt_div_iff₀ (show 0 < 16*(↑(b-1):ℝ) by positivity)).mpr (by rw [mul_comm]; exact s.2)).le
  have e := (add_le_add_left h _).trans cut
  refine ⟨s.1.sparse τ (p.moved σ.symm) q small e,s.1.symm.sparse σ (q.moved τ.symm) p small ?_⟩
  unfold Witness.shared at e ⊢
  rw [inter_comm]
  exact e

#print axioms masks
#print axioms close_sparse
end Trial

end Response.Zigzag.Replica.FibreRepair
