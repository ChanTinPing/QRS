module

public import CriticalQueryActualKeptDisjoint
public import CriticalQueryActualKeptCard
public import CriticalQueryActualReducedStencilAtom
@[expose] public section

/-! The finite input of the signed overlap estimate is now instantiated on the
actual frozen count trace. The initial tape has no previously revealed births,
so an early linear segment need not run into a pre-conditioned label. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
def actual_kept_hull_mark {F : AbstractOrdinalFIFO} {hF : ordinalInvariant F}
    {marks : Finset (Fin F.known)} (s : ℕ) (x : ↥marks) :
    ↥(actualKeptOrdinalHull F hF marks s) := by
  classical
  have hH : x.val∈actualOrdinalHull F marks :=
    marked_in_ancestor_hull (ordinalParentOnRoster F) F.known marks x.property
  refine ⟨⟨x.val,hH⟩,mem_filter.mpr ⟨mem_univ _,Or.inl (?_)⟩⟩
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x.property⟩)

omit [Fintype V] [DecidableEq V] in
theorem actual_kept_hull_mark_read {F : AbstractOrdinalFIFO} {hF : ordinalInvariant F}
    {marks : Finset (Fin F.known)} (s : ℕ) (x : ↥marks) :
    actualKeptOrdinalRank (actual_kept_hull_mark (hF:=hF) s x)=x.val.val := rfl

theorem actual_geometric_stencil_atom_upper
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (F : AbstractOrdinalFIFO) (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hOrd : ordinalInvariant F) (S : Finset (Fin F.known)) (s : ℕ)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1)
    (val : ↥(actualKeptOrdinalHull F hOrd S s)→V) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    probability Q (fun z=>∀ i,(labels z).getD (actualKeptOrdinalRank i) d=val i)≤
      ∏ i,(certifiedActualKeptSource i).weight (ordinaryNeighborLaw G Wh.nonemptyRow) val := by
  apply actual_reduced_stencil_atom_upper G Wh T W d h n a hL hLen hAct hHalfRoot hHalfChild
    actualKeptOrdinalRank F hF certifiedActualKeptSource
  · intro x
    have H := (certified_actual_source_routes x).1
    cases hSrc : certifiedActualKeptSource x with
    | root ht => exact True.intro
    | short y ho ht => exact True.intro
    | mixed l path ht =>
      rw [hSrc] at H
      change l=s at H
      exact H.symm ▸ hMix
  · exact actual_certified_sources_disjoint
  · intro i
    rw [hNoEarlier]
    exact Nat.zero_le _
  · exact fun i=>i.val.val.isLt

#print axioms actual_geometric_stencil_atom_upper
#print axioms actual_kept_hull_mark_read
end
end JSP960.CriticalQuery.FixedSample
