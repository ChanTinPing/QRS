module

public import BookSingleSurvivalActualSpines
public import BookSingleSurvivalSiteReady
@[expose] public section

/-! # The clock integration and host spread use the same witness length -/
namespace JSP960.BookSingleSurvival.LayoutCharge

open TerminalInvariants RemovalProcess Catalog Visits
open PathLayout LayoutDegrees PreparedWitness OffPathTiming PathProjection CompetitionCones
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

theorem addressAt_mem (c : Call Root g os L) (p : List (OfferType os))
    (i : Fin p.length) : addressAt c p i ∈ ancestryAddresses c p := by
  rw [← ancestry_addressAt]
  exact List.getElem_mem _

theorem get_addressAt (c : Call Root g os L) (p : List (OfferType os))
    (a : Address Root g os L) (ha : a ∈ ancestryAddresses c p) :
    ∃ i : Fin p.length, a = addressAt c p i := by
  obtain ⟨j,hj,hval⟩ := List.getElem_of_mem ha
  have hj' : j < p.length := by simpa only [ancestry_length] using hj
  exact ⟨⟨j,hj'⟩,hval.symm.trans (ancestry_addressAt c p ⟨j,hj'⟩)⟩

theorem path_union_eq_clock_image (X : Layout Root os L)
    (focus : Root → Finset (HostEdge g)) :
    (ancestryAddresses (rootCall (L:=L) X.r (focus X.r)) (X.stem++X.left) ++
     ancestryAddresses (rootCall (L:=L) X.s (focus X.s)) (X.stem++X.right)).toFinset =
    (Finset.univ : Finset (Ind X)).image (X.clock focus) := by
  classical
  ext a
  rw [List.mem_toFinset,Finset.mem_image,List.mem_append]
  constructor
  · rintro (ha|ha)
    · obtain ⟨i,hi⟩ := get_addressAt _ _ _ ha
      by_cases hs : i.1 < X.lenStem
      · let j : Fin X.lenStem := ⟨i.1,hs⟩
        have hEq : addressAt_prefix_append X.stem X.left j = i := Fin.ext rfl
        refine ⟨Sum.inl (Sum.inl j.rev),Finset.mem_univ _,?_⟩
        rw [hi,Layout.clock,Fin.rev_rev]
        exact (addressAtAppend (rootCall X.r (focus X.r)) X.stem X.left j).trans
          (congrArg (addressAt (rootCall X.r (focus X.r)) (X.stem ++ X.left)) hEq)
      · have hlen : i.1 < X.stem.length + X.left.length := by
          simpa only [List.length_append] using i.2
        let j : Fin X.lenLeft := ⟨i.1-X.lenStem, by
          change i.1-X.stem.length < X.left.length
          change ¬i.1 < X.stem.length at hs
          omega⟩
        have hEq : X.leftIndex j.rev = i := by
          apply Fin.ext
          simp only [Layout.leftIndex,Fin.rev_rev,j]
          omega
        exact ⟨Sum.inl (Sum.inr j.rev),Finset.mem_univ _,by
          rw [hi,Layout.clock,hEq]⟩
    · obtain ⟨i,hi⟩ := get_addressAt _ _ _ ha
      by_cases hs : i.1 < X.lenStem
      · have hRoots : X.r = X.s := by
          by_cases he : X.r = X.s
          · exact he
          · have hh := X.hRoots he
            simp [Layout.lenStem,hh] at hs
        let j : Fin X.lenStem := ⟨i.1,hs⟩
        have hEq : addressAt_prefix_append X.stem X.right j = i := Fin.ext rfl
        refine ⟨Sum.inl (Sum.inl j.rev),Finset.mem_univ _,?_⟩
        rw [hi,Layout.clock,Fin.rev_rev,hRoots]
        exact (addressAtAppend (rootCall X.s (focus X.s)) X.stem X.right j).trans
          (congrArg (addressAt (rootCall X.s (focus X.s)) (X.stem ++ X.right)) hEq)
      · have hlen : i.1 < X.stem.length + X.right.length := by
          simpa only [List.length_append] using i.2
        let j : Fin X.lenRight := ⟨i.1-X.lenStem, by
          change i.1-X.stem.length < X.right.length
          change ¬i.1 < X.stem.length at hs
          omega⟩
        have hEq : X.rightIndex j.rev = i := by
          apply Fin.ext
          simp only [Layout.rightIndex,Fin.rev_rev,j]
          omega
        exact ⟨Sum.inr j.rev,Finset.mem_univ _,by
          rw [hi,Layout.clock,hEq]⟩
  · rintro ⟨i,_,rfl⟩
    rcases Layout.clock_on_path X focus i with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl (hj.symm ▸ addressAt_mem _ _ j)
    · exact Or.inr (hj.symm ▸ addressAt_mem _ _ j)

theorem path_union_card (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    (ancestryAddresses (rootCall (L:=L) X.r (focus X.r)) (X.stem++X.left) ++
     ancestryAddresses (rootCall (L:=L) X.s (focus X.s)) (X.stem++X.right)).toFinset.card =
    X.lenStem+X.lenLeft+X.lenRight := by
  rw [path_union_eq_clock_image X focus,Finset.card_image_of_injective _
    (X.clock_injective focus)]
  simp [Ind,Slots]

/-- At an actual root the retained ancestry length is the exact exposed
history of its terminal address, including that terminal read. -/
theorem root_path_length_of_last (r : Root) (focus : Finset (HostEdge g))
    (p : List (OfferType os)) (hp : p.length ≤ L+1) (a : Address Root g os L)
    (ha : (ancestryAddresses (rootCall r focus) p).getLast? = some a) :
    p.length = a.1.history.back.length+1 := by
  have hN : 0 < p.length := by
    cases p with
    | nil => simp [ancestryAddresses] at ha
    | cons a p => simp
  let i : Fin p.length := ⟨p.length-1, by omega⟩
  have hA : a = addressAt (rootCall r focus) p i := by
    have hP : (ancestryAddresses (rootCall (L:=L) r focus) p).length - 1 = i.1 := by
      simp [ancestry_length,i]
    rw [List.getLast?_eq_getElem?] at ha
    rw [hP,List.getElem?_eq_getElem (by rw [ancestry_length]; exact i.2),
      ancestry_addressAt _ _ i] at ha
    exact (Option.some.inj ha).symm
  have hW := addressAt_word_length r focus p hp i
  rw [← hA] at hW
  unfold word at hW
  simp only [List.length_append,List.length_reverse,List.length_singleton] at hW
  dsimp [i] at hW
  omega

end
end JSP960.BookSingleSurvival.LayoutCharge

