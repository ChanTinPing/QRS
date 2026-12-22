module

public import TrueFourCycleIndependentOffFreshNamedBranchFailure
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The one real candidate's private branch has exactly the literal
global cone coordinates after prefix lift, not all occurrences of
its physical type. -/
def offFreshPhysicalConeEquiv
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (W : DegreeGateWord) (t : Offer) (hW : (W,t)∈degreeGateDirectRoster T d e p) :
    let K := degreeGateEdgeCatalog T
    let q := degreeGateWordEnd e W
    let j := d-W.length-1
    Option (K.GatedTapeIndex j (K.left q t) (some t) ⊕
      K.GatedTapeIndex j (K.right q t) (some t)) ≃
      {z : ↥(degreeGateDirectRoster T d e p) // DegreeGateClockCone (W,t) z.1} := by
  intro K q j
  let r := degreeGateWordLast p W
  have hs := (degree_gate_direct_roster_spec T d e p W t).mp hW
  have hd : d-W.length=j+1 := by dsimp [j]; have := hs.2.1; omega
  have ht : t∈degreeGateFirstOffers T q r := mem_filter.mpr ⟨hs.2.2.1,hs.2.2.2⟩
  let a : K.privateOffers q r := ⟨t,(degree_gate_edge_catalog_first T q r).symm ▸ ht⟩
  have hCh := (degree_gate_edge_catalog_children T q t (mem_filter.mp ht).2.2).1
  let f i := degreeGatePrependCandidate W (degreeGateCatalogAddress T (j+1) q r ⟨a,i⟩)
  have hMem (i) : f i∈degreeGateDirectRoster T d e p :=
    (degree_gate_prefix_roster_exact T d e p W hs.1 _).mpr
      (hd.symm ▸ degree_gate_catalog_address_mem T (j+1) q r ⟨a,i⟩)
  have hCone (i) : DegreeGateClockCone (W,t) (f i) := by
    rcases i with (_|i)
    · exact Or.inl (by simp [f, degreeGateCatalogAddress, degreeGatePrependCandidate, a, id])
    · rcases i with i|i
      · exact Or.inr ⟨K.left q t,_,List.append_assoc _ _ _⟩
      · exact Or.inr ⟨K.right q t,_,List.append_assoc _ _ _⟩
  refine Equiv.ofBijective (fun i=>⟨⟨f i,hMem i⟩,hCone i⟩) ⟨?_,?_⟩
  · intro i k h
    have hg : f i=f k := congrArg (fun z=>z.1.1) h
    have hs := congrArg Prod.snd hg
    have hF : degreeGateCatalogAddress T (j+1) q r ⟨a,i⟩ =
        degreeGateCatalogAddress T (j+1) q r ⟨a,k⟩ :=
      Prod.ext (List.append_cancel_left (congrArg Prod.fst hg)) hs
    have hI := degree_gate_catalog_address_inj T (j+1) q r hF
    exact eq_of_heq (Sigma.mk.inj hI).2
  · intro z
    rcases z.2 with he | ⟨v,u,hu⟩
    · refine ⟨none,Subtype.ext (Subtype.ext ?_)⟩
      simpa [f, degreeGateCatalogAddress, degreeGatePrependCandidate, a, id] using he
    · let z' : DegreeGateWordOffer := (u,z.1.1.2)
      have hZ : degreeGatePrependCandidate W (degreeGateWordPrepend (t,v) z')=z.1.1 :=
        Prod.ext ((List.append_assoc W [(t,v)] u).symm.trans hu) rfl
      have hLocal : degreeGateWordPrepend (t,v) z'∈degreeGateDirectRoster T (j+1) q r := by
        rw [←hd,←degree_gate_prefix_roster_exact T d e p W hs.1 _,hZ]
        exact z.1.2
      have hv : v∈degreeGateFirstChildren q t := by
        obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hLocal
        rcases mem_insert.mp hb' with hh|hh
        · have hh' := congrArg Prod.fst hh
          simp [degreeGateWordPrepend] at hh'
        · obtain ⟨v',hv',hv''⟩ := mem_biUnion.mp hh
          obtain ⟨w,_,hw⟩ := mem_image.mp hv''
          have hh := congrArg Prod.fst hw
          simp only [degreeGateWordPrepend,List.cons.injEq,Prod.mk.injEq] at hh
          simpa only [hh.1.1,hh.1.2] using hv'
      have hTail := (degree_gate_direct_child_roster T j q r t v ht hv z').mp hLocal
      obtain ⟨b,hb⟩ := degree_gate_catalog_address_surj T j v (some t) z' hTail
      rw [hCh] at hv
      rcases mem_insert.mp hv with hv|hv
      · subst v
        refine ⟨some (.inl b),Subtype.ext (Subtype.ext ?_)⟩
        exact (congrArg (fun x=>degreeGatePrependCandidate W
          (degreeGateWordPrepend (t,K.left q t) x)) hb).trans hZ
      · have hv := mem_singleton.mp hv
        subst v
        refine ⟨some (.inr b),Subtype.ext (Subtype.ext ?_)⟩
        exact (congrArg (fun x=>degreeGatePrependCandidate W
          (degreeGateWordPrepend (t,K.right q t) x)) hb).trans hZ

#print axioms offFreshPhysicalConeEquiv
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
