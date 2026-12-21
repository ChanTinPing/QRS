module

public import RemovalTerminalLawEarlyTrackingBFLRoleOuterAverage
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem bflOuterRole_edges_excluded_by_degree {N : ℕ} (a b : Fin N) (g : Graph)
    (hg : g.Nodup) :
    (g.toFinset \ bflOuterRoleEdges a b g).card≤degree g a.val+degree g b.val := by
  classical
  let A := g.toFinset.filter (fun e => e.1=a.val ∨ e.2=a.val)
  let B := g.toFinset.filter (fun e => e.1=b.val ∨ e.2=b.val)
  have hA (u : ℕ) :
      (g.toFinset.filter (fun e => e.1=u ∨ e.2=u)).card=degree g u := by
    have h : g.toFinset.filter (fun e => e.1=u ∨ e.2=u)=(g.filter (incident u)).toFinset := by
      ext e
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_filter,incident,Bool.or_eq_true,decide_eq_true_eq]
      constructor <;> rintro ⟨he,ha|ha⟩
      · exact ⟨he,Or.inl ha.symm⟩
      · exact ⟨he,Or.inr ha.symm⟩
      · exact ⟨he,Or.inl ha.symm⟩
      · exact ⟨he,Or.inr ha.symm⟩
    rw [h,List.toFinset_card_of_nodup (List.Nodup.filter _ hg)]
    simp [degree,List.countP_eq_length_filter]
  have hE : g.toFinset \ bflOuterRoleEdges a b g=A∪B := by
    ext e
    simp only [Finset.mem_sdiff,bflOuterRoleEdges,A,B,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [hE]
  exact (Finset.card_union_le A B).trans_eq (by simp [A,B,hA])

theorem bflOuterRole_pool_nonempty_of_degree {N : ℕ} (a b : Fin N) (g : Graph)
    (hg : g.Nodup) (hMass : degree g a.val+degree g b.val<g.toFinset.card) :
    (bflOuterRoleEdges a b g).Nonempty := by
  by_contra! h
  have hE := h
  have H := bflOuterRole_edges_excluded_by_degree a b g hg
  rw [hE,Finset.sdiff_empty] at H
  omega

set_option maxHeartbeats 1600000 in
/-- Maximal true terminal roles have no feedback; their small error is
relative to the full count and pays explicitly for the host edges
that are incident to either pinned root. -/
theorem bflRole_outer_terminal_from_box (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (hs : LadderGood s)
    (hw : BFLBoundedWord M w) (h : ladderRun emptyLadder w=some s)
    (hm : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hY : w[y-1]?≠some .escape)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer)
    (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N) (hnd : g.Nodup)
    (hMass : degree g a.val+degree g b.val<g.toFinset.card)
    (r C L δ η : ℝ) (hr : 0≤r) (hδ : 0≤δ) (hη : 0≤η)
    (hrow : ∀ e∈g.toFinset,
      |((trackingWedges T g e).card:ℝ)-3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)|≤r)
    (hC : ∀ u∈bflOuterRolePool a b g,
      |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ)-C|≤δ)
    (hL : ∀ u∈bflOuterRolePool a b g,
      L≤(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ))
    (hScale : δ≤η*L) :
    let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    |bflRoleNumerator s hs.1 N a b T g (y,s.last)-μ*W|≤
        W*r*(η+((degree g a.val+degree g b.val:ℕ):ℝ)/(bflOuterRoleEdges a b g).card) := by
  classical
  let P := bflOuterRolePool a b g
  let E := bflOuterRoleEdges a b g
  let W := (bflRootedCopies s hs.1 N a b g:ℝ)
  let Y u := (bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ)
  have hz := (ladder_count_exponents s w h).1
  have hℓ : M+1≤w.length := by rcases hm with h|h|h <;> omega
  have hI := bfl_marked_incoming M hM w s h hw s.last (by omega) le_rfl
  have hy' : 2≤y := by
    rcases (hI.1 y).mp hy with H|H
    · omega
    · have H' := (hI.2.2 y H).2
      split at H' <;> omega
  have hErase := bflOuter_exact_erase_terminal M hM w s h hw hm y hy hY
  have hE := bflOuterRole_pool_nonempty_of_degree a b g hnd hMass
  have Hb := bflOuterRole_covariance_center s hs y hy hy' N a b g hErase T hG hE r C δ hr hδ hrow hC
  have hY' := bflOuterRole_fibres_total s hs y hy hy' N a b g hErase
  have hW : (P.card:ℝ)*L≤W := by
    change W=∑ u∈P,Y u at hY'
    rw [hY',←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum hL
  have hA : (P.card:ℝ)*r*δ≤W*r*η := by
    have HP : (P.card:ℝ)*δ≤W*η := by
      calc
        _ ≤ (P.card:ℝ)*(η*L) := mul_le_mul_of_nonneg_left hScale (Nat.cast_nonneg _)
        _ = ((P.card:ℝ)*L)*η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hW hη
    nlinarith only [mul_le_mul_of_nonneg_right HP hr]
  have hB : ((g.toFinset \ E).card:ℝ)≤((degree g a.val+degree g b.val:ℕ):ℝ) := by
    exact_mod_cast bflOuterRole_edges_excluded_by_degree a b g hnd
  have hD := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hr) (Nat.cast_nonneg E.card))
    (show 0≤W by dsimp [W]; positivity)
  dsimp only at Hb ⊢
  refine Hb.trans ((add_le_add hA hD).trans_eq ?_)
  dsimp only [W,E]
  ring

end JSP960.RemovalTerminalLaw
