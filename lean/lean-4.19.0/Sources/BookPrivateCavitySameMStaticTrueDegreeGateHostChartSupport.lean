module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartThird
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateRealWordTrace (e : ℕ×ℕ) (V : DegreeGateWord) :=
  degreeGateOrientedTrace e (degreeGateOrientedWords e V)

theorem degree_gate_real_trace_append (e : ℕ×ℕ) (V W : DegreeGateWord) :
    degreeGateRealWordTrace e (V++W) =
      degreeGateRealWordTrace e V ++ degreeGateRealWordTrace (degreeGateOrientedEnd e V) W := by
  induction V generalizing e with
  | nil => rfl
  | cons z V ih =>
    have h (e : ℕ×ℕ) (V : DegreeGateWord) :
        degreeGateRealWordTrace e (z::V) =
          (e,(degreeGateOrientedLabel e z).1)::
            degreeGateRealWordTrace (degreeGateOrientedNext e (degreeGateOrientedLabel e z)) V := rfl
    rw [List.cons_append,h,h,ih,List.cons_append]
    rfl

def degreeGateRealTraceEdges (F : List ((ℕ×ℕ)×ℕ)) : Finset Edge :=
  F.toFinset.biUnion fun z => {canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2}

private theorem degree_gate_finset_biUnion_union {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A B : Finset α) (F : α→Finset β) :
    (A∪B).biUnion F = A.biUnion F ∪ B.biUnion F := by
  ext x
  simp [Finset.mem_biUnion, or_and_right]
  exact exists_or

theorem degree_gate_real_trace_edges_append (F J : List ((ℕ×ℕ)×ℕ)) :
    degreeGateRealTraceEdges (F++J) = degreeGateRealTraceEdges F ∪ degreeGateRealTraceEdges J := by
  simp [degreeGateRealTraceEdges,List.toFinset_append,degree_gate_finset_biUnion_union]

theorem degree_gate_chart_address_edges (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e : Edge) (he : e∈C.graph) :
    degreeGateRealTraceEdges (degreeGateRealWordTrace (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs e he)) =
      ((degreeGateAncestralBirths C hs e he).toFinset.biUnion degreeGateSpokes).image (degreeGatePaintEdge C.φ) := by
  generalize hTop : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      simp [degree_gate_resource_address_root,degreeGateRealWordTrace,degreeGateOrientedTrace,
        degreeGateOrientedWords,degreeGateRealTraceEdges,degreeGateAncestralBirths]
    · let t := degreeGateBirthOf hs e he hR
      obtain ⟨ht,hChild⟩ := degree_gate_birth_of_spec hs e he hR
      change t∈C.roster at ht
      change degreeGateBirthChild t e at hChild
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases C e t ht hChild
      have hPrev := ih p.2 (hp.2.trans_le hTop.le) p hp.1 rfl
      have hAddr := degree_gate_birth_address_of_known C hs t ht e he hChild
      have hL := degree_gate_address_allowed C hs T hT p hp.1
      let F := degreeGateOrientedEnd (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs p hp.1)
      have hF := degree_gate_oriented_end_sound T (C.φ 0,C.φ 1) none _ hL
      change degreeGateOrderedState F =
        degreeGateWordEnd (degreeGatePaintEdge C.φ (0,1)) (degreeGateResourceAddress C hs p hp.1) at hF
      rw [degree_gate_address_current] at hF
      rw [hAddr,degree_gate_real_trace_append,degree_gate_real_trace_edges_append,hPrev]
      have hA : degreeGateAncestralBirths C hs e he = degreeGateAncestralBirths C hs p hp.1 ++ [t] := by
        rw [degreeGateAncestralBirths,dite_eq_right hR]
      rw [hA,List.toFinset_append,degree_gate_finset_biUnion_union,Finset.image_union]
      congr 1
      change degreeGateRealTraceEdges (degreeGateRealWordTrace F [(C.physical t,degreeGatePaintEdge C.φ e)]) =
        (([t] : List Offer).toFinset.biUnion degreeGateSpokes).image (degreeGatePaintEdge C.φ)
      have hThird : degreeGateThird (degreeGateOrderedState F) (C.physical t) = C.φ t.c := by
        rw [hF]
        exact degree_gate_painted_birth_third C t ht
      change canonicalEdge F.1 F.2=canonicalEdge (C.φ t.a) (C.φ t.b) at hF
      rw [show degreeGateRealWordTrace F [(C.physical t,degreeGatePaintEdge C.φ e)] =
          [(F,degreeGateThird (degreeGateOrderedState F) (C.physical t))] from rfl,hThird]
      rcases degree_gate_canonical_pair_cases _ _ _ _ hF with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
        simp [degreeGateRealTraceEdges,degreeGateSpokes,degreeGatePaintEdge,h₁,h₂,Finset.pair_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
