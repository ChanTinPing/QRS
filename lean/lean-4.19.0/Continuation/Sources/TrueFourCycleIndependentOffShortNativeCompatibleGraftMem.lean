module

public import TrueFourCycleIndependentOffShortNativeCompatibleSigma
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Full exact finite relabelling at fixed e,τ,k,a,b. The positive
window margin ensures every re-rooted marked word has the required
remaining depth; it is not an extra filter on relaxed trunks. -/
theorem off_short_native_compatible_graft_mem
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (ha : a≤L) (hb : b≤L)
    (x : OffShortNativeCompatibleSigma N d a b k G τ e) :
    offShortNativeCompatibleGraft N d a b k G τ e x∈
      offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort := by
  rcases x with ⟨p,D⟩
  let z := p.val.val
  let f := offShortActualLocalPivot N d a b G p.val
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp p.val.property
  obtain ⟨⟨m,n⟩,hmn,hz⟩ := Finset.mem_image.mp hx
  obtain ⟨hR,hNe,hSame,hML,hNL,hCut⟩ := Finset.mem_filter.mp hmn
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  have hgF : g=f.val := congrArg Prod.fst hz
  have hM : m.1=z.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hz
  have hN : n.1=z.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hz
  have hτ : m.2=τ := (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hz).trans p.property.2
  have hW : z.2.1.1.length=a+1 := hM ▸ hML
  have hV : z.2.1.2.length=b+1 := hN ▸ hNL
  have hNe' : z.2.1.1≠z.2.1.2 := by
    intro h
    exact hNe (Prod.ext (hM.trans (h.trans hN.symm)) hSame)
  have hCut' : ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<1 :=
    fun i=>by simpa only [hM,hN] using hCut i
  obtain ⟨Q,hQL,hQW,hQV⟩ := off_short_native_raw_parts_exist z.2.1.1 z.2.1.2 0
    ((hCut' 0).mpr (by decide))
  have hEmpty : Q.earlier=[] := List.length_eq_zero_iff.mp hQL
  have hU : (Q.terminal,Q.leftStart)::Q.left=z.2.1.1 := by
    simpa [OffShortRawParts.leftWord,hEmpty] using hQW
  have hV' : (Q.terminal,Q.rightStart)::Q.right=z.2.1.2 := by
    simpa [OffShortRawParts.rightWord,hEmpty] using hQV
  have hUlen : Q.left.length=a := by
    have h := congrArg List.length hU
    rw [List.length_cons,hW] at h
    exact Nat.add_right_cancel h
  have hVlen : Q.right.length=b := by
    have h := congrArg List.length hV'
    rw [List.length_cons,hV] at h
    exact Nat.add_right_cancel h
  have hfW : DegreeGateWordOfferOK T f.val d z.2.1.1 τ := by
    simpa only [hgF,hM,hτ] using (degree_gate_direct_roster_spec T d g none m.1 m.2).mp hm
  have hfV : DegreeGateWordOfferOK T f.val d z.2.1.2 τ := by
    simpa only [hgF,hN,←hSame,hτ] using (degree_gate_direct_roster_spec T d g none n.1 n.2).mp hn
  have hVdepth : z.2.1.2.length<d-k := by omega
  have hfW' : DegreeGateWordOfferOK T f.val (d-D.val.length) ((Q.terminal,Q.leftStart)::Q.left) τ := by
    rw [hU,D.property.1]
    exact ⟨hfW.1,(by omega),hfW.2.2⟩
  have hfV' : DegreeGateWordOfferOK T f.val (d-D.val.length) ((Q.terminal,Q.rightStart)::Q.right) τ := by
    rw [hV',D.property.1]
    exact ⟨hfV.1,hVdepth,hfV.2.2⟩
  obtain ⟨_,hGeom⟩ := Finset.mem_filter.mp p.property.1
  have hCard : (offNativePairFootprint f.val z.2.1.1 z.2.1.2).card=
      2+z.2.1.1.length+(z.2.1.2.length-1) := by
    have hh := hGeom.1
    change (offNativePairFootprint f.val z.2.1.1 z.2.1.2).card=3+a+b at hh
    omega
  have hOrig := off_short_actual_clean_back_chain_gives_oriented_entry N d B L J a b G base Q.terminal τ
    e f hSort he Q.leftStart Q.rightStart Q.left Q.right D.val D.property.2.1
    (by rwa [D.property.1]) (by rwa [D.property.1]) ha hb hUlen hVlen hfW' hfV'
    (by simpa only [hU,hV'] using hNe')
    (by simpa only [hU,hV'] using fun h=>(Nat.lt_irrefl 1) ((hCut' 1).mp h))
    (by simpa only [offShortTrueNonnested,hU,hV',p.property.2] using hGeom.2)
    (by simpa only [hU,hV'] using hCard)
    (by simpa only [offShortActualLocalStart,hU,hV'] using D.property.2.2)
  apply Finset.mem_filter.mpr
  refine ⟨?_,?_,?_⟩
  · simpa only [D.property.1,hU,hV',offShortNativeCompatibleGraft] using hOrig
  · change (((D.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw) ++ z.2.1.1).length = k+1+a
    simp [D.property.1,hW,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · change (((D.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw) ++ z.2.1.2).length = k+1+b
    simp [D.property.1,hV,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
