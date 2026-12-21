module

public import ZigzagRepairNextSiteTypical
public import ZigzagPosMomLedgerSite
public import ZigzagPosMomLedgerLong
public import ZigzagPosMomLedgerTerms
@[expose] public section

/-! Instantiate the one-sided clipping and large-overlap estimates
at actual retained assignments. -/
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

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

open Filter
open scoped Topology
variable {η : ℝ} {u a : ℕ → ℕ}

theorem longTerm_le (a d : Trial G (c+1) K room) (h : Conditions n (c+1) η)
    (t : Typical G (c+1)) (q : Sample (seen G (c+1)) d.V d.P d.k)
    (σ : a.Site) (τ : d.Site) (ht : τ ∈ sites (seen G (c+1)) d.V d.P) :
    longTerm a d σ τ ≤
      (2:ℝ)^((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)) \ Zigzag.holes (seen G (c+1))).card *
        exp ((internal d.P).card * Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ)) := by
  have dis : (d.P : Set (Block n)).PairwiseDisjoint id :=
    fun _ hD _ hE ne => (mem_filter.mp d.partition).2.2.2 _ hD _ hE ne
  have eq : (internal (d.blocksAt τ)).card = (internal d.P).card := internal_rename_card _ τ.symm dis
  rw [←eq]
  exact long_bound h t (q.admitted _ ht) _

#print axioms longTerm_le
end Transition

end Response.Zigzag.Replica.FibreRepair
