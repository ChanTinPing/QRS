module

public import BookPrivateCavitySameMStaticForestReverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*} [DecidableEq V]

theorem walk_mem_head_or_tail (N : V→Finset V) {k : ℕ} {a : V} {q : List V}
    (h : IsHostWalkFrom N k a q) (S : Finset V) (ha : a∈S) (x : V) (hx : x∈q) :
    x∈S∪q.tail.toFinset := by
  cases h <;> simp_all
  aesop

theorem fresh_attachment_from_mark (N : V→Finset V) (hSym : ∀ x y,y∈N x→x∈N y)
    (S : Finset V) (x : V) (K : ℕ)
    (h : ∃ k≤K,∃ w : List V, IsHostWalkFrom N k x w ∧ w.Nodup ∧ w.getLastD x∈S) :
    ∃ k≤K,∃ p∈outwardAttachmentRoster N S k,x∈S∪p.tail.toFinset := by
  obtain ⟨k,hk,w,hW,hN,hLast⟩ := h
  obtain ⟨l,hl,p,hP,hPrefix,hEnd,hFresh⟩ := hostWalk_firstHit_attachment N S hW x hLast
  let q := p.reverse
  have hRev := hostWalk_reverse_to_start N hSym hP x
  refine ⟨l,hl.trans hk,q,?_,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨p.getLastD x,hEnd,(fixedStartHostWalk_spec _ _ _ _).mpr hRev⟩,
      ?_,?_⟩
    · exact (List.nodup_reverse.mpr (hPrefix.sublist.nodup hN))
    · intro y hy
      unfold q at hy
      rw [List.tail_reverse,List.mem_reverse] at hy
      exact hFresh y hy
  · have hx : x∈q := by
      unfold q
      rw [List.mem_reverse]
      cases hP <;> simp
    exact walk_mem_head_or_tail N hRev S hEnd x hx

theorem marks_covered_by_forest (N : V→Finset V) (hSym : ∀ x y,y∈N x→x∈N y)
    (marks : List V) (K : ℕ) (S : Finset V)
    (h : ∀ x∈marks, ∃ k≤K,∃ w : List V, IsHostWalkFrom N k x w ∧ w.Nodup ∧ w.getLastD x∈S) :
    ∃ ks : List ℕ, ks.length=marks.length ∧ ks.sum≤marks.length*K ∧
      ∃ ps∈forestAttachmentRoster N ks S,∀ x∈marks,x∈forestTouched S ps := by
  induction marks generalizing S with
  | nil => exact ⟨[],rfl,by simp,[],Finset.mem_singleton.mpr rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,hk,p,hP,hxp⟩ := fresh_attachment_from_mark N hSym S x K (h x List.mem_cons_self)
    let T := S∪p.tail.toFinset
    have hRest : ∀ x∈xs, ∃ k≤K,∃ w : List V, IsHostWalkFrom N k x w ∧ w.Nodup ∧ w.getLastD x∈T := by
      intro a ha
      obtain ⟨k,hk,w,hw,hn,he⟩ := h a (List.mem_cons_of_mem x ha)
      exact ⟨k,hk,w,hw,hn,Finset.mem_union_left _ he⟩
    obtain ⟨ks,hL,hSum,ps,hPs,hCover⟩ := ih T hRest
    refine ⟨k::ks,by simp [hL],?_,p::ps,?_,?_⟩
    · rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      omega
    · exact Finset.mem_biUnion.mpr ⟨p,hP,Finset.mem_image.mpr ⟨ps,hPs,rfl⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact forestTouched_seed_subset T ps hxp
      · exact hCover a ha

end JSP960.BookPrivateCavity.SameM
