module

public import RemovalTerminalLawEarlyTrackingBFLSignedCovariance
public import BookPrivateCavityBFLForwardActualGuard
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1100000 in
/-- Closing a real rooted edge by one new vertex. Each forbidden old
label costs at most one in the true codegree, so the collision bound is
linear in the template size even without a strong host degree estimate. -/
theorem bflRole_append_triangle_error (s : LadderState) (hs : LadderGood s)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ e∈g,e.1<e.2)
    (x : ℕ) (he : (x,s.last)∈s.edges) :
    let t := ladderAppend s (some x)
    let ht : 1≤t.last := by have := hs.1; change 1≤s.last+1; omega
    let R := bflRoleNumerator s hs.1 N a b T g (x,s.last)
    let W := (bflRootedCopies t ht N a b g:ℝ)
    let B := (bflRootedCopies s hs.1 N a b g:ℝ)
    W≤R ∧ R≤W+(s.last+1)*B := by
  classical
  have hx := (hs.2.1 (x,s.last) he).1
  let t := ladderAppend s (some x)
  have htr : 1≤t.last := by have := hs.1; change 1≤s.last+1; omega
  let F := ladderLiveRoster s hs.1 N a b g
  let A (f : Fin (s.last+1)→Fin N) :=
    ((ladderAppendFiber s (some x) hs.1 N a b g f).card:ℝ)
  let Y (f : Fin (s.last+1)→Fin N) :=
    ((trackingWedges T g (canonicalEdge (bflVertex s f x) (bflVertex s f s.last))).card:ℝ)
  have hv : ∀ u∈(some x : Option ℕ),u<s.last := by
    intro u hu
    simp only [Option.mem_def,Option.some.injEq] at hu
    exact hu ▸ hx
  have hfib := ladderAppend_roster_fiber_sum s (some x) hs hv N a b g
  have hsum : (bflRootedCopies t htr N a b g:ℝ)=∑ f∈F,A f := by
    have hc := congrArg (fun n : ℕ => (n:ℝ)) hfib
    simp only [Nat.cast_sum] at hc
    exact hc
  have hY (f) (hf : f∈F) :
      Y f=((ladderForwardCandidates s (some x) g f).card:ℝ) := by
    have H := (bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf
    have hEdge := H.2.2.2 (x,s.last) he
    have hne : f (Fin.last s.last)≠f ⟨x,by omega⟩ := by
      intro hh
      have hh' := congrArg Fin.val (H.1 hh)
      simp at hh'
      omega
    have hb := bflHostNeighbors_inter_card_wedges g (f (Fin.last s.last)) (f ⟨x,by omega⟩)
      hne T hT hg
    rw [ladderForwardCandidates_some s g f x hx,hb]
    have hOne : bflVertex s f x=(f ⟨x,by omega⟩).val := by
      unfold bflVertex
      rw [dite_eq_left (by omega : x<s.last+1)]
    have hOther : bflVertex s f s.last=(f (Fin.last s.last)).val := by
      unfold bflVertex
      rw [dite_eq_left (by omega : s.last<s.last+1)]
      rfl
    have hsymmetric : canonicalEdge (f (Fin.last s.last)).val (f ⟨x,by omega⟩).val =
        canonicalEdge (bflVertex s f x) (bflVertex s f s.last) := by
      rw [hOne,hOther]
      simp [canonicalEdge,min_comm,max_comm]
    rw [hsymmetric,allPairWedges_eq_live T g _ hEdge]
  have Hcell (f) (hf : f∈F) : A f≤Y f ∧ Y f≤A f+(s.last+1:ℕ) := by
    have HC := forwardCandidates_card f (ladderForwardCandidates s (some x) g f)
    have hf' := ladderAppendFiber_card s (some x) hs hv N a b g f hf
    rw [←hf'] at HC
    rw [hY f hf]
    dsimp only [A]
    exact ⟨by exact_mod_cast HC.2,by exact_mod_cast Nat.sub_le_iff_le_add.mp HC.1⟩
  change (bflRootedCopies t htr N a b g:ℝ)≤(∑ f∈F,Y f) ∧
    (∑ f∈F,Y f)≤(bflRootedCopies t htr N a b g:ℝ)+(s.last+1:ℝ)*(bflRootedCopies s hs.1 N a b g:ℝ)
  rw [hsum]
  constructor
  · exact Finset.sum_le_sum fun f hf => (Hcell f hf).1
  · refine (Finset.sum_le_sum fun f hf => (Hcell f hf).2).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    change _ = (∑ f∈F,A f)+(s.last+1:ℝ)*(F.card:ℝ)
    push_cast
    ring

theorem bflRole_terminal_feedback (s : LadderState) (hs : LadderGood s)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (x : ℕ) (he : (x,s.last)∈s.edges) (q B κ : ℝ) :
    let t := ladderAppend s (some x)
    let ht : 1≤t.last := by have := hs.1; change 1≤s.last+1; omega
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    let W' := (bflRootedCopies t ht N a b g:ℝ)
    let X := W-q*B
    let X' := W'-κ*W
    let R := bflRoleNumerator s hs.1 N a b T g (x,s.last)
    0≤R-κ*q*B-(κ*X+X') ∧ R-κ*q*B-(κ*X+X')≤(s.last+1:ℝ)*W := by
  have H := bflRole_append_triangle_error s hs N a b T g hT hg x he
  dsimp only at H ⊢
  constructor <;> linarith only [H.1,H.2]

end JSP960.RemovalTerminalLaw
