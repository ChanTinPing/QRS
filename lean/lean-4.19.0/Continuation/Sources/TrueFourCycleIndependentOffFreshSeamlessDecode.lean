module

public import TrueFourCycleActualAnchorLink
public import BookPrivateCavitySameMStaticTrueDegreeGateForkIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- Physical retained-host link, not the forest of ordinary births:
in this sector the joined walk can close a link cycle. -/
def offFreshPhysicalLink (G : Graph) (a x y : ℕ) : Prop :=
  x≠y ∧ x≠a ∧ y≠a ∧ edge a x∈G.toFinset ∧
  edge a y∈G.toFinset ∧ edge x y∈G.toFinset

theorem off_fresh_physical_link_symm (G : Graph) (a : ℕ) :
    ∀ ⦃x y⦄, offFreshPhysicalLink G a x y → offFreshPhysicalLink G a y x := by
  rintro x y ⟨hxy,hxa,hya,hax,hay,hxyE⟩
  exact ⟨hxy.symm,hya,hxa,hay,hax,by rwa [edge_comm]⟩

/-- L lists the first arm's vertices before the common endpoint v.
R lists the second arm's vertices before v in the reverse (return)
order. The physical output has one occurrence of v at the split. -/
def offFreshJoin {V : Type*} (L R : List V) (v : V) : List V :=
  L ++ v::R

theorem off_fresh_join_decode {V : Type*} (L R : List V) (v : V) :
    (offFreshJoin L R v).take (L.length+1)=L++[v] ∧
    ((offFreshJoin L R v).drop L.length).reverse=(v::R).reverse ∧
    (offFreshJoin L R v).length-1=L.length+R.length := by
  have he : offFreshJoin L R v=(L++[v])++R := by simp [offFreshJoin]
  refine ⟨?_,?_,?_⟩
  · rw [he,List.take_append]
    simp
  · unfold offFreshJoin
    rw [List.drop_append]
    simp
  · simp [offFreshJoin]

/-- Shared physical endpoint, prescribed ordered split: the
chronological outward right arm is the reverse of the return segment.
The only linking edge is already in the left outward arm. -/
theorem off_fresh_join_physical_chain (G : Graph) (a v : ℕ) (L R : List ℕ)
    (hL : (L++[v]).IsChain (offFreshPhysicalLink G a))
    (hR : ((v::R).reverse).IsChain (offFreshPhysicalLink G a)) :
    (offFreshJoin L R v).IsChain (offFreshPhysicalLink G a) := by
  let q := offFreshPhysicalLink G a
  have hR' : (v::R).IsChain q := by
    have H : (v::R).IsChain (flip q) := (List.isChain_reverse (R := q)).mp hR
    exact H.imp (fun _ _ h=>off_fresh_physical_link_symm G a h)
  have hLeft := List.isChain_append.mp hL
  change (L++v::R).IsChain q
  rw [List.isChain_append]
  refine ⟨hLeft.1,hR',?_⟩
  simpa using hLeft.2.2

theorem off_fresh_join_nodup {V : Type*} (L R : List V) (v : V)
    (hL : L.Nodup) (hR : R.Nodup) (hvL : v∉L) (hvR : v∉R)
    (hDisjoint : L.Disjoint R) :
    (offFreshJoin L R v).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨hL,List.nodup_cons.mpr ⟨hvR,hR⟩,?_⟩
  apply List.disjoint_left.mpr
  intro w hw h
  rcases List.mem_cons.mp h with he | hr
  · exact hvL (he ▸ hw)
  · exact List.disjoint_left.mp hDisjoint hw hr

/-- When the starting focuses agree, mark the closing endpoint
instead of requiring the entire list to be injective. For this
presentation the closing endpoint is on the returning arm; if only
the other arm is nonempty, first swap the ordered orientations. -/
theorem off_fresh_join_closed_core {V : Type*} (L R : List V) (v a : V)
    (hN : (offFreshJoin L R v).Nodup) :
    offFreshJoin L (R++[a]) v=(offFreshJoin L R v)++[a] ∧
    (offFreshJoin L R v).Nodup := by
  exact ⟨by simp [offFreshJoin],hN⟩

#print axioms off_fresh_join_decode
#print axioms off_fresh_join_physical_chain
#print axioms off_fresh_join_nodup
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
