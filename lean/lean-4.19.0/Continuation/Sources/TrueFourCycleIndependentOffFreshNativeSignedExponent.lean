module

public import TrueFourCycleIndependentOffFreshWitnessCleanDistinctFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Literal first candidate of a formal address (the named mark if
already in the current row). -/
def offFreshFormalHeadOffer (m : DegreeGateWordOffer) : Offer :=
  match m.1 with
  | [] => m.2
  | (t,_)::_ => t

theorem off_fresh_roster_first_candidate
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T (d+1) e p) :
    let t := offFreshFormalHeadOffer m
    t∈degreeGateFirstOffers T e p ∧ DegreeGateBelowCandidate e t m := by
  obtain ⟨W,a⟩ := m
  cases W with
  | nil => exact ⟨(degree_gate_direct_root_offer T d e p a).mp hm,Or.inl rfl⟩
  | cons z W =>
    obtain ⟨t,r⟩ := z
    have hSpec := (degree_gate_direct_roster_spec T (d+1) e p ((t,r)::W) a).mp hm
    obtain ⟨ht,hNot,hE,hR,hNe,_⟩ := hSpec.1
    have hr : r∈degreeGateFirstChildren e t := mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hR⟩
    exact ⟨mem_filter.mpr ⟨ht,hNot,hE⟩,Or.inr ⟨r,hr,List.prefix_append _ _⟩⟩

/-- Parity exponent for the literal common prefix of the two marked
formal paths. The four-world fork is a product for distinct
candidate names, and gains one minus when a common candidate
splits into two children. -/
def offFreshNativeSignedExponent : ℕ→DegreeGateWordOffer→DegreeGateWordOffer→ℕ
  | 0,_,_ => 0
  | d+1,m,n =>
    match m.1,n.1 with
    | (t,l)::L,(u,r)::R =>
      if t=u then
        if l=r then offFreshNativeSignedExponent d (L,m.2) (R,n.2)+1
        else L.length+R.length+3
      else m.1.length+n.1.length+2
    | _,_ => m.1.length+n.1.length+2

#print axioms off_fresh_roster_first_candidate
#print axioms offFreshNativeSignedExponent
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
