module

public import TrueFourCycleIndependentOffFreshReducedPhysicalRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Deterministic saturation of the actual family on the same
canonical atlas: two marked words with a common entrance, a simple
reduced physical read and actual fresh gate satisfy the exact
positive-support geometry required by the native paid coefficient.
The nonempty arm selected for dropping the second copy is the
right arm; the other ordered case is obtained by swapping roles. -/
theorem off_fresh_native_atlas_of_actual_reduced_physical_read
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (a v z k : ℕ) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let V := degreeGateResourceAddress S hs e (S.live t ht).1
    let W := degreeGateResourceAddress S hs f (S.live u hu).1
    let O := (S.φ 0,S.φ 1)
    let Left := (degreeGateOrientedWords O V).map Prod.fst
    let Right := (degreeGateOrientedWords O W).map Prod.fst
    let Read := O.1::O.2::(Left++(Right.take (Right.length-1)).drop k)
    OffFreshFormalFocus S a v e → OffFreshFormalFocus S a v f →
    f.1=a → V≠W → k≤V.length → k<W.length →
    (∀ i<k,DegreeGateSharedIndex V W i) →
    Read.Nodup → z∉Read →
    canonicalEdge (S.φ a) v∈(S.physical t).edges →
    degreeGateThird (canonicalEdge (S.φ a) v) (S.physical t)=z →
    OffFreshAtlasGeometry S hs t u ht hu := by
  intro e f V W O Left Right Read hFocusT hFocusU hFirst hDiff hK hPos hShared hSimple hFresh hRim hTip
  obtain ⟨b,c,hab,hac,hbc,hbv,hcv,hLeft,hRight⟩ :=
    off_fresh_same_atlas_distinct_meeting_copies S hs t u ht hu a v hFocusT hFocusU hDiff
  have hNonRoot : f≠(0,1) := by
    intro he
    have hRoot (g : Edge) (hg : g∈S.graph) (h : g=(0,1)) :
        degreeGateResourceAddress S hs g hg=[] := by
      subst g
      exact degree_gate_resource_address_root S hs
    have hw' : W=[] := hRoot f (S.live u hu).1 he
    rw [hw',List.length_nil] at hPos
    omega
  have h2 : f.2=c := by
    change f=canonicalEdge a c at hRight
    have hFirstC := congrArg Prod.fst hRight
    change f.1=min a c at hFirstC
    have hMin : min a c=a := hFirstC.symm.trans hFirst
    have hLe : a≤c := by
      by_contra hn
      have hh : c<a := lt_of_not_ge hn
      rw [min_eq_right hh.le] at hMin
      exact hh.ne hMin
    exact (congrArg Prod.snd hRight).trans (max_eq_right hLe)
  obtain ⟨P,A,B,hPLeft,hPRight,hLen⟩ :=
    off_fresh_actual_formal_lists_trunk_and_terminal S hs e f (S.live t ht).1 (S.live u hu).1
      k hNonRoot hK hPos hShared
  rw [h2] at hPRight
  let L := (degreeGateAncestralBirths S hs e (S.live t ht).1).map Offer.c
  let R := (degreeGateAncestralBirths S hs f (S.live u hu).1).map Offer.c
  have hLm : L.map S.φ=Left := by
    have h := off_fresh_actual_ancestry_oriented_top_word S hs T hT e (S.live t ht).1
    simpa only [L,List.map_map,Function.comp_def] using h
  have hRm : R.map S.φ=Right := by
    have h := off_fresh_actual_ancestry_oriented_top_word S hs T hT f (S.live u hu).1
    simpa only [R,List.map_map,Function.comp_def] using h
  have hEq := off_fresh_joined_reduced_read_eq S.φ L R P A B c k hPLeft hPRight hLen
  rw [hLm,hRm] at hEq
  have hEq' : (0::1::(P++A++B)).map S.φ=Read := hEq
  have hEntry : (((0::1::P)++(A++B)).map S.φ).Nodup := by
    have hSet : (0::1::P)++(A++B)=(0::1::(P++A++B)) := by simp [List.append_assoc]
    rw [hSet,hEq']
    exact hSimple
  rw [List.map_append] at hEntry
  obtain ⟨hNP,hNAB,hDis⟩ := List.nodup_append'.mp hEntry
  have hFace := off_fresh_face_exact_from_real_tip (S.physical t) (S.φ a) v z hRim hTip
  refine off_fresh_actual_joined_atlas_chart S hs t u ht hu P A B a b c z
    hPLeft hPRight hbc hab hac (hbv.trans hcv.symm) hNP hNAB hDis ?_ hLeft hRight ?_
  · rw [hEq']
    exact hFresh
  · simpa only [hbv] using hFace

#print axioms off_fresh_native_atlas_of_actual_reduced_physical_read
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
