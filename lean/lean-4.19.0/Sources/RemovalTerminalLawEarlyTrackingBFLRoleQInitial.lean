module

public import RemovalTerminalLawEarlyTrackingBFLRoleComplete
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

theorem bflRole_complete_wedges {N : ℕ} (a b : Fin N) (hab : a≠b) (g : Graph)
    (T : Finset Offer) (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ e∈g,e.1<e.2)
    (hG : ∀ i j : Fin N,i≠j → canonicalEdge i.val j.val∈g) :
    (allPairWedges T g (canonicalEdge a.val b.val)).card=N-2 := by
  have he : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hv : ∀ x∈(some 0:Option ℕ),x<emptyLadder.last := by simp [emptyLadder]
  rw [←bflRole_one_count a b hab g T hT hg]
  change (ladderLiveRoster (ladderAppend emptyLadder (some 0)) (by decide) N a b g).card=_
  rw [bflRole_complete_append_exact emptyLadder g (some 0) a b he hv hG]
  change bflRootedCopies emptyLadder he.1 N a b g*(N-2)=_
  rw [bflRole_empty_count a b hab g,one_mul]

theorem bflRole_initial_triangle_count (N : ℕ) (g : Graph) (T : Finset Offer)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hG : ∀ i j : Fin N,i≠j → canonicalEdge i.val j.val∈g) :
    (liveProposals T g).card*3=g.toFinset.card*(N-2) := by
  classical
  have hc : ∀ ed∈g.toFinset, (trackingWedges T g ed).card=N-2 := by
    intro e he
    have he' := List.mem_toFinset.mp he
    have H := hg e he'
    let a : Fin N := ⟨e.1,H.1.trans H.2⟩
    let b : Fin N := ⟨e.2,H.2⟩
    have hne : a≠b := fun h => H.1.ne (congrArg Fin.val h)
    have heq : canonicalEdge a.val b.val=e := by
      ext <;> simp [a,b,canonicalEdge,min_eq_left H.1.le,max_eq_right H.1.le]
    rw [←allPairWedges_eq_live T g e he',←heq]
    exact bflRole_complete_wedges a b hne g T hT (fun f hf => (hg f hf).1) hG
  have hb := liveProposals_card_via_codegrees T g
  have hn : (∑ e∈g.toFinset,((trackingWedges T g e).card:ℝ))=
      (g.toFinset.card:ℝ)*((N-2:ℕ):ℝ) := by
    rw [show (∑ e∈g.toFinset,((trackingWedges T g e).card:ℝ))=
      ∑ _∈g.toFinset,((N-2:ℕ):ℝ) from Finset.sum_congr rfl (fun e he => by rw [hc e he])]
    simp
  rw [hn,mul_comm (3:ℝ)] at hb
  exact_mod_cast hb.symm

end JSP960.RemovalTerminalLaw
