module

public import BookPrivateCavitySameMStaticTrueDegreeGateForwardWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_address_extends {s u : DegreeGateCoverChart} (hs : DegreeGateTreeChart s)
    (hu : DegreeGateTreeChart u) (h : DegreeGateExtends s u) (e : Edge) (he : e∈s.graph) :
    degreeGateResourceAddress u hu e (h.sub e he)=degreeGateResourceAddress s hs e he := by
  generalize hx : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases heR : e=(0,1)
    · subst e
      rw [degree_gate_resource_address_root,degree_gate_resource_address_root]
    · let t := degreeGateBirthOf hs e he heR
      have ht := degree_gate_birth_of_spec hs e he heR
      have hp := degree_gate_tree_parent_decreases s e t ht.1 ht.2
      rw [degree_gate_birth_address_of_known u hu t (h.roster_sub ht.1) e (h.sub e he) ht.2,
        degree_gate_birth_address_of_known s hs t ht.1 e he ht.2]
      rw [h.tag_eq t ht.1,h.edgeLabel e he]
      congr 1
      exact ih (degreeGateBirthParent t).2 (hp.2.trans_le hx.le) _ hp.1 rfl

theorem degree_gate_address_layers (T : Finset Offer) (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) {i j : ℕ} (hij : i≤j)
    (e : Edge) (he : e∈(degreeGateLayers T s i).graph) :
    degreeGateResourceAddress (degreeGateLayers T s j) (degree_gate_tree_layers T s hs j) e
        ((degree_gate_layers_extends s T hij).sub e he)=
      degreeGateResourceAddress (degreeGateLayers T s i) (degree_gate_tree_layers T s hs i) e he :=
  degree_gate_address_extends _ _ (degree_gate_layers_extends s T hij) e he

/-- Constructive lift of a physical forward word, with typed incidence
and no backtracking, into every sufficiently deep genuine chart. -/
def degreeGateAllowedWord (T : Finset Offer) : Edge→Option Offer→List (Offer×Edge)→Prop
  | _,_,[]=>True
  | e,p,(t,r)::A=>t∈T ∧ some t≠p ∧ e∈t.edges ∧ r∈t.edges ∧ r≠e ∧ degreeGateAllowedWord T r (some t) A

theorem degree_gate_word_lift_layers (T : Finset Offer) (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hT : degreeGateTyped s T) (A : List (Offer×Edge)) :
    ∀ (i j : ℕ) (hij : i+A.length≤j), ∀ e : Edge, ∀ he : e∈(degreeGateLayers T s i).graph,
    let u := degreeGateLayers T s j
    let hTree := degree_gate_tree_layers T s hs j
    let h₀ := (degree_gate_layers_extends s T (show i≤j from (Nat.le_add_right i A.length).trans hij)).sub e he
    degreeGateAllowedWord T (degreeGatePaintEdge u.φ e)
      ((degreeGateResourceAddress u hTree e h₀).getLast?.map Prod.fst) A →
    ∃ f : Edge,∃ hf : f∈u.graph,
      degreeGateResourceAddress u hTree f hf=degreeGateResourceAddress u hTree e h₀++A := by
  induction A with
  | nil =>
    intro i j hj e he u hTree h₀ hA
    exact ⟨e,h₀,by simp⟩
  | cons z A ih =>
    obtain ⟨t,r⟩ := z
    intro i j hj e he u hTree h₀ hA
    have hJi : i+1≤j := by simp at hj; omega
    let hLayer := degree_gate_layers_extends s T hJi
    obtain ⟨ht,hBack,hE,hR,hNe,hTail⟩ := hA
    have hFull : degreeGateFullAt u t e :=
      hLayer.full e ((degree_gate_layer_extends T (degreeGateLayers T s i)).sub e he) t
        (degree_gate_layer_full T (degreeGateLayers T s i) e he t ht)
    obtain ⟨q,hq,f,hf,hT_eq,hPar,hChild,hProj,hAddr⟩ :=
      degree_gate_forward_word u hTree e h₀ t hFull hE (fun h=>hBack h.symm) r hR hNe
    have hInc : e∈q.edges := by rw [←hPar]; simp [degreeGateBirthParent,Offer.edges]
    have hEarly : q∈(degreeGateLayers T s (i+1)).roster :=
      degree_gate_layer_earliest s T hT he hq hInc
    have hf' : f∈(degreeGateLayers T s (i+1)).graph := by
      apply eligible_iff_edges.mp ((degreeGateLayers T s (i+1)).live q hEarly) f
      rcases hChild with h|h
      · exact (congrArg (fun z=>z∈q.edges) h).mpr (by simp [Offer.edges])
      · exact (congrArg (fun z=>z∈q.edges) h).mpr (by simp [Offer.edges])
    have hCond : degreeGateAllowedWord T (degreeGatePaintEdge u.φ f)
        ((degreeGateResourceAddress u hTree f hf).getLast?.map Prod.fst) A := by
      rw [hProj,hAddr]
      simpa using hTail
    have hIndex : i+1+A.length≤j := by simp at hj; omega
    obtain ⟨z,hz,hZ⟩ := ih (i+1) j hIndex f hf' hCond
    exact ⟨z,hz,by rw [hZ,hAddr,List.append_assoc];rfl⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
