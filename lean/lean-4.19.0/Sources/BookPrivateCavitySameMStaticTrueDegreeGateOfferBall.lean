module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordBall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def DegreeGateWordOfferOK (T : Finset Offer) (e : Edge) (d : ℕ) (w : DegreeGateWord) (τ : Offer) : Prop :=
  degreeGateAllowedWord T e none w ∧ w.length<d ∧ τ∈T ∧
    some τ≠degreeGateWordLast none w ∧ degreeGateWordEnd e w∈τ.edges

theorem degree_gate_physical_ball_offers (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (w : DegreeGateWord) (τ : Offer) :
    let s := degreeGateCoverStart u v s0
    let hS := degree_gate_tree_start u v s0
    let c := degreeGateLayers T s d
    let hc := degree_gate_tree_layers T s hS d
    (∃ t : Offer,∃ ht : t∈c.roster,degreeGateOfferAddress c hc t ht=(w,τ)) ↔
      DegreeGateWordOfferOK T (canonicalEdge u v) d w τ := by
  intro s hS c hc
  have hTyped : degreeGateTyped s T := by
    intro t ht
    have h0 : t∈(∅:Finset Offer) := ht
    simp at h0
  have hRoot : (0,1)∈s.graph := hS.root_mem
  have hExt := degree_gate_layers_extends s T (Nat.zero_le d)
  have hφ : degreeGatePaintEdge c.φ (0,1)=canonicalEdge u v := by
    rw [hExt.edgeLabel (0,1) hRoot]
    rfl
  constructor
  · rintro ⟨t,ht,h⟩
    let e := degreeGateBirthParent t
    have he : e∈c.graph := (c.live t ht).1
    have hw : degreeGateResourceAddress c hc e he=w := congrArg Prod.fst h
    have ht' : c.physical t=τ := congrArg Prod.snd h
    have hParent : e∈t.edges := by simp [e,degreeGateBirthParent,Offer.edges]
    have hProj := mem_image_of_mem (degreeGatePaintEdge c.φ) (List.mem_toFinset.mpr hParent)
    rw [c.label t ht,ht'] at hProj
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←hw,←hφ]
      exact degree_gate_address_allowed c hc T (degree_gate_layers_typed s T hTyped d) e he
    · rw [←hw]
      exact degree_gate_offer_parent_radius u v s0 T d t ht
    · rw [←ht']
      exact degree_gate_layers_typed s T hTyped d t ht
    · rw [←hw,←ht']
      exact degree_gate_birth_no_backtrack c hc t ht
    · rw [←hw,←hφ,degree_gate_address_current]
      exact List.mem_toFinset.mp hProj
  · intro H
    obtain ⟨hAllowed,hLen,hτ,hBack,hInc⟩ := H
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    let k := degreeGateLayers T s j
    let hk := degree_gate_tree_layers T s hS j
    obtain ⟨e,he,heW⟩ := (degree_gate_physical_ball_words u v s0 T j w).mpr ⟨hAllowed,by omega⟩
    let hstep := degree_gate_layer_extends T k
    have heC : e∈c.graph := hstep.sub e he
    have hA : degreeGateResourceAddress c hc e heC=w :=
      (degree_gate_address_extends hk hc hstep e he).trans heW
    have hE : degreeGatePaintEdge c.φ e∈τ.edges := by
      rw [←degree_gate_address_current c hc e heC,hφ,hA]
      exact hInc
    obtain ⟨t,ht,htype,hT⟩ := degree_gate_layer_full T k e he τ hτ hE
    have hp : degreeGateBirthParent t=e := by
      have hC : e=degreeGateBirthParent t ∨ degreeGateBirthChild t e := by
        simpa [degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using hT
      rcases hC with h|h
      · exact h.symm
      · have hl := degree_gate_birth_last_address c hc t ht e heC h
        change c.physical t=τ at htype
        rw [htype,hA] at hl
        apply False.elim
        apply hBack
        simp [degreeGateWordLast,hl]
    refine ⟨t,ht,Prod.ext ?_ htype⟩
    have hEq := congrArg
      (fun r=>if hr : r∈c.graph then degreeGateResourceAddress c hc r hr else []) hp
    have hMem : degreeGateBirthParent t∈c.graph := (c.live t ht).1
    exact ((by simpa only [dite_eq_left hMem,dite_eq_left heC] using hEq :
      degreeGateResourceAddress c hc (degreeGateBirthParent t) hMem=
        degreeGateResourceAddress c hc e heC)).trans hA
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
