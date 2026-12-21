module

public import CriticalQueryTrueResidualForestNativeCorePlantedPacketTV
@[expose] public section

/-! Chronological ordinal labels for planted FIFO decorations. The roots
occupy the initial block, later labels are assigned in birth order, and
the count tape alone assigns a parent to each newborn ordinal. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

structure ForestPlantedOrdinalFrame where
  processed : ℕ
  known : ℕ
  parentPairs : Finset (ℕ×ℕ)

def ForestPlantedOrdinalFrame.empty (n : ℕ) : ForestPlantedOrdinalFrame :=
  ⟨0,n,∅⟩

def ForestPlantedOrdinalFrame.step (D : ForestPlantedOrdinalFrame) (c : Option ℕ) :
    ForestPlantedOrdinalFrame :=
  match c with
  | none=>D
  | some k=>⟨D.processed+1,D.known+k,
      D.parentPairs∪(range k).image (fun j=>(D.processed,D.known+j))⟩

def forestPlantedOrdinalDecode (s : ℕ) (c : List (Option ℕ)) : ForestPlantedOrdinalFrame :=
  c.foldl ForestPlantedOrdinalFrame.step (ForestPlantedOrdinalFrame.empty s)

def forestPlantedOrdinalFromTape (s W : ℕ) :
    (n : ℕ)→Path (Option (Fin (W+3))) n→ForestPlantedOrdinalFrame
  | n,w=>forestPlantedOrdinalDecode s ((finalHistory n [] w).reverse.map (Option.map Fin.val))

variable {V : Type*} [DecidableEq V]

def forestPlantedMapPairs (L : List V) (d : V) (E : Finset (ℕ×ℕ)) : Finset (V×V) :=
  E.image (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d))

def forestPlantedPhysicalParentRow (x : V) (B : Finset V) : Finset (V×V) :=
  B.image (fun y=>(x,y))

theorem forest_planted_ordinal_extend_old (L B : List V) (d : V) (E : Finset (ℕ×ℕ))
    (hE : ∀ e∈E,e.1<L.length∧e.2<L.length) :
    forestPlantedMapPairs (L++B) d E=forestPlantedMapPairs L d E := by
  unfold forestPlantedMapPairs
  apply image_congr
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := hE (i,j) h
  simp only [Prod.map_apply,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_append_left hj]

theorem forest_planted_ordinal_parent_row (L B : List V) (d x : V) (i : ℕ)
    (hi : i<L.length) (hx : L.getD i d=x) :
    forestPlantedMapPairs (L++B) d ((range B.length).image (fun j=>(i,L.length+j)))=
      forestPlantedPhysicalParentRow x B.toFinset := by
  unfold forestPlantedMapPairs forestPlantedPhysicalParentRow
  rw [image_image]
  ext a
  simp only [mem_image,mem_range,List.mem_toFinset,Function.comp_apply,Prod.map_apply,
    List.getD_eq_getElem?_getD,List.getElem?_append_left hi,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have hxp : (L[i]?).getD d=x := hx
  simp only [hxp]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [List.getElem?_eq_getElem hj,Option.getD_some] at h
    exact ⟨B[j],List.getElem_mem hj,h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨i,hi,by rw [List.getElem?_eq_getElem hi,Option.getD_some]; exact h⟩

omit [DecidableEq V] in
theorem forest_planted_label_at_queue_head (L : List V) (d x : V) (i : ℕ) (q : List V)
    (h : L.drop i=x::q) : i<L.length ∧ L.getD i d=x := by
  have hi : i<L.length := by
    by_contra! H
    have he : L.drop i=[] := List.drop_eq_nil_of_le H
    rw [he] at h
    contradiction
  refine ⟨hi,?_⟩
  have hh := congrArg (fun t : List V=>t[0]?) h
  change (L.drop i)[0]?=(x::q)[0]? at hh
  rw [List.getElem?_drop,Nat.add_zero] at hh
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some] using
    congrArg (fun z : Option V=>z.getD d) hh

#print axioms forest_planted_ordinal_parent_row
#print axioms forest_planted_label_at_queue_head
end
end JSP960.CriticalQuery.FixedSample
