module

public import TrueFourCycleIndependentOffFreshMergedBirthsNodup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Reverse direction of the reduced read test on the actual paid
roster. Retaining only one formal meeting copy gives a simple
painted read; the fresh terminal third label is absent from it.
This establishes the stochastic host path's eligibility without
a separate injectivity assumption on the entire cover. -/
theorem off_fresh_paid_atlas_reduced_read_simple
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S) (hS : OffFreshUniqueBirthTops S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (k a b c z : ℕ) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let V := degreeGateResourceAddress S hs e (S.live t ht).1
    let W := degreeGateResourceAddress S hs f (S.live u hu).1
    let L := degreeGateAncestralBirths S hs e (S.live t ht).1
    let R := degreeGateAncestralBirths S hs f (S.live u hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    let O := (S.φ 0,S.φ 1)
    let left := (degreeGateOrientedWords O V).map Prod.fst
    let right := (degreeGateOrientedWords O W).map Prod.fst
    let Read := O.1::O.2::(left++(right.take (right.length-1)).drop k)
    k≤V.length → k<W.length → (∀ i, DegreeGateSharedIndex V W i ↔ i<k) →
    f=(a,c) → OffFreshSolePair S.φ (↑U : Set ℕ) b c →
    z∉S.φ '' (↑U : Set ℕ) → Read.Nodup ∧ z∉Read := by
  intro e f V W L R U O left right Read hkL hkR hCut hFc hAlias hTip
  have hNonRoot : f≠(0,1) := by
    intro h
    have hRoot (g : Edge) (hg : g∈S.graph) (hG : g=(0,1)) :
        degreeGateResourceAddress S hs g hg=[] := by
      subst g
      exact degree_gate_resource_address_root S hs
    have hW : W=[] := hRoot f (S.live u hu).1 h
    rw [hW,List.length_nil] at hkR
    omega
  have hFc' : f.2=c := congrArg Prod.snd hFc
  obtain ⟨P,A,B,hLA,hRA,hLen⟩ :=
    off_fresh_actual_formal_lists_trunk_and_terminal S hs e f (S.live t ht).1 (S.live u hu).1
      k hNonRoot hkL hkR (fun i hi=>(hCut i).mpr hi)
  rw [hFc'] at hRA
  let F := 0::1::(P++A++B)
  have hDrop : (P++B++[c]).drop P.length=B++[c] := by
    rw [List.append_assoc,List.drop_left]
  have hParsed : (L++R.drop k).map Offer.c=(P++A++B)++[c] := by
    rw [List.map_append,List.map_drop,hLA,hRA,←hLen,hDrop]
    simp [List.append_assoc]
  have hN := off_fresh_actual_merged_formal_birth_list_nodup S hs e f
    (S.live t ht).1 (S.live u hu).1 k hkL hkR.le hCut
  change (L++R.drop k).Nodup at hN
  have hMem (q : Offer) (hq : q∈L++R.drop k) : q∈S.roster := by
    rcases List.mem_append.mp hq with hq|hq
    · exact (degree_gate_ancestral_births_geom S hs e (S.live t ht).1).1 (List.mem_toFinset.mpr hq)
    · exact (degree_gate_ancestral_births_geom S hs f (S.live u hu).1).1
        (List.mem_toFinset.mpr (List.mem_of_mem_drop hq))
  have hTopN : ((L++R.drop k).map Offer.c).Nodup :=
    (List.nodup_map_iff_inj_on hN).mpr (fun q hq r hr hqR=>hS (hMem q hq) (hMem r hr) hqR)
  have h0 : 0∉ (L++R.drop k).map Offer.c := by
    intro h
    obtain ⟨q,_,hEq⟩ := List.mem_map.mp h
    have ha := q.ab
    have hb := q.bc
    omega
  have h1 : 1∉ (L++R.drop k).map Offer.c := by
    intro h
    obtain ⟨q,_,hEq⟩ := List.mem_map.mp h
    have ha := q.ab
    have hb := q.bc
    omega
  have hFormalAll : (F++[c]).Nodup := by
    change (0::1::((P++A++B)++[c])).Nodup
    rw [←hParsed]
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨h1,hTopN⟩⟩
    intro h
    rcases List.mem_cons.mp h with he|he
    · exact Nat.zero_ne_one he
    · exact h0 he
  have hFormal := (List.nodup_append'.mp hFormalAll).1
  have hNo : c∉F := fun h => List.disjoint_left.mp (List.nodup_append'.mp hFormalAll).2.2 h (by simp)
  have hU : U=(0::1::(L.map Offer.c++R.map Offer.c)).toFinset :=
    off_fresh_actual_enrolled_union_tops S hs t u ht hu
  have hSub (x : ℕ) (hx : x∈F) : x∈(↑U : Set ℕ) := by
    rw [hU]
    exact ((off_fresh_reduced_top_support_read
      (L.map Offer.c) (R.map Offer.c) P A B c hLA hRA hNo x).mp hx).1
  have hPaintN := off_fresh_painted_join_nodup hAlias F hFormal hSub hNo
  have hL : (L.map Offer.c).map S.φ=left := by
    simpa only [List.map_map,Function.comp_def] using
      off_fresh_actual_ancestry_oriented_top_word S hs T hT e (S.live t ht).1
  have hR : (R.map Offer.c).map S.φ=right := by
    simpa only [List.map_map,Function.comp_def] using
      off_fresh_actual_ancestry_oriented_top_word S hs T hT f (S.live u hu).1
  have hEq := off_fresh_joined_reduced_read_eq S.φ (L.map Offer.c) (R.map Offer.c)
    P A B c k hLA hRA hLen
  rw [hL,hR] at hEq
  have hEq' : F.map S.φ=Read := hEq
  refine ⟨hEq' ▸ hPaintN,?_⟩
  rw [←hEq']
  intro hz
  obtain ⟨x,hx,hxz⟩ := List.mem_map.mp hz
  exact hTip ⟨x,hSub x hx,hxz⟩

#print axioms off_fresh_paid_atlas_reduced_read_simple
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
