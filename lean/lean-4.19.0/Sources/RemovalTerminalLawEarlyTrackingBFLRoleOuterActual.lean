module

public import RemovalTerminalLawEarlyTrackingBFLRoleOuterBudget
public import BookPrivateCavityBFLActualAuxGuard
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_outer_pool_injective {N : ℕ} (a b : Fin N) (hab : a≠b)
    (g : Graph) (y j : ℕ) (hy : 2≤y) (hj : y<j)
    (u : Fin N×Fin N) (hu : u∈bflOuterRolePool a b g) :
    Set.InjOn (bflOuterRoleAnchors y a b u) (bflOuterRoots j y) := by
  classical
  obtain ⟨ha,hb,hc,hd,he,_⟩ := (Finset.mem_filter.mp hu).2
  have hY0 : y≠0 := by omega
  have hY1 : y≠1 := by omega
  have hJ0 : j≠0 := by omega
  have hJ1 : j≠1 := by omega
  have hJY : j≠y := by omega
  intro x hx x' hx' H
  have hx₀ : x=0 ∨ x=1 ∨ x=y ∨ x=j := by simpa [bflOuterRoots] using hx
  have hx₀' : x'=0 ∨ x'=1 ∨ x'=y ∨ x'=j := by simpa [bflOuterRoots] using hx'
  rcases hx₀ with rfl|rfl|rfl|rfl <;> rcases hx₀' with rfl|rfl|rfl|rfl <;>
    simp_all [bflOuterRoleAnchors,Ne.symm]

theorem bflRole_outer_chart_valid (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (hs : LadderGood s) (hw : BFLBoundedWord M w)
    (h : ladderRun emptyLadder w=some s) (hm : bflOuterMaximal M w)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hY : w[y-1]?≠some .escape) :
    OuterChartValid M w y s := by
  have hz := (ladder_count_exponents s w h).1
  have hℓ : M+1≤w.length := by rcases hm with h|h|h <;> omega
  have hI := bfl_marked_incoming M hM w s h hw s.last (by omega) le_rfl
  have hy' : 2≤y := by
    rcases (hI.1 y).mp hy with H|H
    · omega
    · have H' := (hI.2.2 y H).2
      split at H' <;> omega
  exact ⟨h,hw,hm,hy,hY,(hs.2.1 _ hy).1,hy'⟩

set_option maxHeartbeats 2300000 in
theorem bflRole_outer_terminal_actual {N M : ℕ} (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (hs : LadderGood s)
    (hw : BFLBoundedWord M w) (h : ladderRun emptyLadder w=some s)
    (hm : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hY : w[y-1]?≠some .escape)
    (a b : Fin N) (hab : a≠b) (z : TrackingState) (T : Finset Offer)
    (hG : ∀ e∈z.graph,e.1<e.2 ∧ e.2<N) (hnd : z.graph.Nodup)
    (hMass : degree z.graph a.val+degree z.graph b.val<z.graph.toFinset.card)
    (r η : ℝ) (hr : 0≤r) (hp : 0<sharedBFLp N z.index) (hη : 2*(N:ℝ)^(-η)≤1/2)
    (hi : z.index≤sharedBFLH N) (hOuter : ¬outerFamilyBad M N η z)
    (hrow : ∀ e∈z.graph.toFinset,
      |((trackingWedges T z.graph e).card:ℝ)-3*((liveProposals T z.graph).card:ℝ)/(z.graph.toFinset.card:ℝ)|≤r) :
    let μ := 3*((liveProposals T z.graph).card:ℝ)/(z.graph.toFinset.card:ℝ)
    let W := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    |bflRoleNumerator s hs.1 N a b T z.graph (y,s.last)-μ*W|≤
      W*r*(4*(N:ℝ)^(-η)+
        ((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card) := by
  let C := (N:ℝ)^(bflOuterFree s.last y).card*(sharedBFLp N z.index)^(bflOuterEdges s y).card
  have hC : 0≤C := by unfold C; positivity
  have hε : 0≤2*(N:ℝ)^(-η) := by positivity
  have hCh := bflRole_outer_chart_valid M hM w s hs hw h hm y hy hY
  have hB : ∀ u∈bflOuterRolePool a b z.graph,
      |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) z.graph:ℝ)-C|≤2*(N:ℝ)^(-η)*C := by
    intro u hu
    have hIn := bflRole_outer_pool_injective a b hab z.graph y s.last hCh.two hCh.before u hu
    by_contra! H
    apply hOuter
    refine ⟨w,y,s,bflOuterRoleAnchors y a b u,hCh,hIn,hi,?_⟩
    change _ ≤ |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) z.graph:ℝ)-
      (N:ℝ)^(bflOuterFree s.last y).card*(((N.choose 2:ℝ)-3*((min z.index (sharedBFLH N):ℕ):ℝ))/
        (N.choose 2:ℝ))^(bflOuterEdges s y).card|
    rw [min_eq_left hi]
    have hi' : z.index≤BookSingleSurvival.IntegerCut.actualCut (1/10000000000:ℝ) N := hi
    rw [min_eq_left hi']
    exact H.le
  have H := bflRole_outer_terminal_relative M hM w s hs hw h hm y hy hY a b z.graph T hG hnd
    hMass r C (2*(N:ℝ)^(-η)) hr hC hε hη hrow hB
  dsimp only at H ⊢
  simpa only [show (2:ℝ)*(2*(N:ℝ)^(-η))=4*(N:ℝ)^(-η) by ring] using H

end JSP960.RemovalTerminalLaw
