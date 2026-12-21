module


public import BookPrivateCavitySameMStaticObservedNativeEndpoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.CodegreeMomentAssembly
open Reservoir Filter
open scoped BigOperators Topology

theorem physicalRank_degree_sum (N : ℕ) (g : Graph) (hLab : ∀ e∈g,e.1<e.2 ∧ e.2<N) :
    (∑ i : Fin N,degree g i.val)=2*g.length := by
  classical
  induction g with
  | nil => simp [degree]
  | cons e g ih =>
    have he := hLab e (List.mem_cons_self)
    have hg : ∀ z∈g,z.1<z.2 ∧ z.2<N := fun z hz=>hLab z (List.mem_cons_of_mem _ hz)
    let a : Fin N := ⟨e.1,he.1.trans he.2⟩
    let b : Fin N := ⟨e.2,he.2⟩
    have hab : a≠b := fun h=>he.1.ne (congrArg Fin.val h)
    have hSel (i : Fin N) : incident i.val e=true ↔ i=a ∨ i=b := by
      simp only [incident,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · intro h
        exact h.elim (fun hh=>Or.inl (Fin.ext hh)) (fun hh=>Or.inr (Fin.ext hh))
      · rintro (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hCount : (∑ i : Fin N, if incident i.val e then 1 else 0)=2 := by
      rw [←Finset.card_filter]
      have hEq : ((Finset.univ : Finset (Fin N)).filter (fun i=>incident i.val e=true))={a,b} := by
        ext i
        simp [hSel]
      rw [hEq]
      simp [hab]
    have hStep : ∀ i : Fin N,degree (e::g) i.val=(if incident i.val e then 1 else 0)+degree g i.val := by
      intro i
      unfold degree
      cases h : incident i.val e <;> simp [List.countP_cons,h,Nat.add_comm]
    simp_rw [hStep]
    rw [Finset.sum_add_distrib,hCount,ih hg]
    simp only [List.length_cons]
    omega

theorem rankCarrier_edgeCount_eq (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    (staticGraphEdgeCount (physicalStaticRankCarrier V r)).val =
      (actualRankTerminal (physicalCompleteOffers (Fintype.card V+2)) (physicalCompleteGraph (Fintype.card V+2)) r).length := by
  classical
  let N := Fintype.card V+2
  let G := physicalStaticRankCarrier V r
  let g := actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r
  let e := staticCarrierRelabel V
  have hLab : ∀ k∈g,k.1<k.2 ∧ k.2<N := fun _=>physicalRankTerminal_labels N r
  have h1 : (∑ u,graphVertexDeg G.1 u)=(∑ i : Fin N,degree g i.val) := by
    change (∑ u,graphVertexDeg (finiteTerminalGraphBool e g) u)=_
    simp_rw [finiteTerminalGraphBool_degree e g (physicalRankTerminal_nodup N r) hLab]
    exact e.sum_comp (fun i=>degree g i.val)
  have h2 := bool_degree_sum_edges G.1 G.2.1 G.2.2.1
  change (∑ u,graphVertexDeg G.1 u)=2*(staticGraphEdgeCount G).val at h2
  rw [physicalRank_degree_sum N g hLab] at h1
  change (staticGraphEdgeCount G).val=g.length
  omega

theorem rankCarrier_edgeCount_mod_three (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    (staticGraphEdgeCount (physicalStaticRankCarrier V r)).val%3=(Fintype.card V+2).choose 2%3 := by
  rw [rankCarrier_edgeCount_eq]
  let N := Fintype.card V+2
  have hRuns : Runs (physicalCompleteGraph N) (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r) :=
    terminalGraph_runs _ _ r
  rw [run_edgeCount_mod_three hRuns]
  change (physicalCompleteEdges N).toList.length%3=N.choose 2%3
  rw [Finset.length_toList,physicalCompleteEdges_card]

end JSP960.BookPrivateCavity.SameM

