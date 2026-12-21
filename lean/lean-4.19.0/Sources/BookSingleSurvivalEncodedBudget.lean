module

public import BookSingleSurvivalActualShapeLabels
@[expose] public section

/-! # The finite shape alphabet covers the actual marked birth labels -/
namespace JSP960.BookSingleSurvival.EncodedBudget

open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open Catalog Visits PriorCompetition SeedAndAncestors PathLayout SiteReady
open ShapeCode LayoutCharge LayoutDegrees ScaffoldClosure HostFreeShape
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

theorem ancestry_append (c : Call Root g os L) (p q : List (OfferType os)) :
    ancestryAddresses c (p++q) = ancestryAddresses c p ++ ancestryAddresses (follow c p) q := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih =>
    change (c,a) :: ancestryAddresses (nextCall (c,a)) (p++q) =
      (c,a) :: (ancestryAddresses (nextCall (c,a)) p ++
        ancestryAddresses (follow (nextCall (c,a)) p) q)
    rw [ih]

theorem path_slot_card (hw : ∀ T ∈ os, Eligible g T)
    {get : Address Root g os L → ℝ} {fuel : Nat} {c : Call Root g os L}
    {t : ℝ} {p : List (OfferType os)} (hr : Regular (physicalCall c))
    (h : pathConditions get fuel c t p) :
    ∀ a ∈ ancestryAddresses c p, (physicalCall a.1).focus.card ≤ 2 := by
  intro a ha
  obtain ⟨i,rfl⟩ := get_addressAt c p a ha
  rcases (valid_slot hw hr h i).2 with hh | ⟨T,_,_,hC⟩
  · rw [hh.2]; norm_num
  · exact hC.le

theorem born_label_mem {a : Address Root g os L} {z : Nat} (h : BornOver a z) :
    z ∈ faceVerts a.2.1 := by
  obtain ⟨x,y,_,hV⟩ := h
  rw [hV]
  simp

/-- Separate segment payloads may be glued into the one forward array
used by the host-free decoder; old and new endpoint tags use positions
of this array, not arbitrary host vertices. -/
def packed (x y z : List (Bool × Nat)) (i : Fin (x.length+y.length+z.length)) : Bool × Nat :=
  (x++y++z)[i.1]'(by simpa only [List.length_append] using i.2)

theorem packed_splits (x y z : List (Bool × Nat)) :
    let bits := fun i => (packed x y z i).1
    let labels := fun i => (packed x y z i).2
    makeSegment bits labels 0 x.length (by omega) = x ∧
      makeSegment bits labels x.length y.length (by omega) = y ∧
      makeSegment bits labels (x.length+y.length) z.length (by omega) = z := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packed,zero_add,Prod.mk.eta]
    rw [List.getElem_append_left (by simpa only [List.length_append] using
      (lt_of_lt_of_le hj (Nat.le_add_right x.length y.length))),List.getElem_append_left hj]
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packed,Prod.mk.eta]
    rw [List.getElem_append_left (by simpa only [List.length_append] using Nat.add_lt_add_left hj x.length),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  · apply List.ext_getElem (by simp [makeSegment])
    intro i hi hj
    simp only [makeSegment,List.getElem_ofFn,packed,Prod.mk.eta]
    rw [List.getElem_append_right (by simpa only [List.length_append] using Nat.le_add_right (x.length+y.length) i)]
    simp [List.length_append]

theorem packed_range (x y z : List (Bool × Nat)) (v : Nat) :
    (∃ i, (packed x y z i).2 = v) ↔ v ∈ (x++y++z).map Prod.snd := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi]
    apply List.mem_map.mpr
    exact ⟨_,List.getElem_mem _,rfl⟩
  · intro h
    obtain ⟨q,hq,hv⟩ := List.mem_map.mp h
    obtain ⟨i,hi,heq⟩ := List.getElem_of_mem hq
    have hI : i < x.length + y.length + z.length := by simpa only [List.length_append] using hi
    exact ⟨⟨i,hI⟩,(congrArg Prod.snd heq).trans hv⟩

/-- An extra endpoint is either one of the fixed seed's labels or one
of the decoded birth labels. A separate new-endpoint tag is harmless
and costs only one further polynomial factor if left explicit. -/
abbrev ExtraTag (v₀ j : Nat) := Fin v₀ ⊕ Fin j

def endpointTag {v₀ j : Nat} (seed : Fin v₀ → Nat) (labels : Fin j → Nat) :
    ExtraTag v₀ j → Nat
  | .inl i => seed i
  | .inr i => labels i

theorem endpoint_tag_mem {v₀ j : Nat} (seed : Fin v₀ → Nat) (labels : Fin j → Nat)
    (y : Nat) (h : (∃ i, seed i = y) ∨ (∃ i, labels i = y)) :
    ∃ i : ExtraTag v₀ j, endpointTag seed labels i = y := by
  rcases h with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨.inl i,hi⟩
  · exact ⟨.inr i,hi⟩

theorem enlarged_encoding_count (n v₀ a b c : Nat) :
    Fintype.card ((Skeleton v₀ a b c × (Fin (a+b+c) → Fin n)) × Fin (a+b+c)) =
      16 * (2*n)^(a+b+c) * (v₀+a+b+c) * (a+b+c) := by
  rw [Fintype.card_prod,label_and_pivot_count,Fintype.card_fin]

/-- The actual selected address set supplies all physical labels.
After adding one explicit tag for the new endpoint, both ends of the
unique extra edge are determined by the finite code. -/
theorem encode_actual_layout {v₀ n a b c : Nat}
    (hw : ∀ T ∈ os, Eligible g T)
    (root : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (r s : Fin 4) (seed : Fin v₀ → Nat)
    (p l w : List (OfferType os))
    (ha : p.length = a) (hb : l.length = b) (hc : w.length = c)
    (get : Address Root g os L → ℝ) (fuel : Nat) (t : ℝ)
    (hr : Regular (physicalCall (rootCall (L:=L) (os:=os) (root r) (focus (root r)))))
    (hs : Regular (physicalCall (rootCall (L:=L) (os:=os) (root s) (focus (root s)))))
    (hp : pathConditions get fuel (rootCall (root r) (focus (root r))) t (p++l))
    (hq : pathConditions get fuel (rootCall (root s) (focus (root s))) t (p++w))
    (hStem : root r = root s ∨ p = [])
    (z : Address Root g os L → Nat) (new old : Nat)
    (hBirth : ∀ o ∈ ancestryAddresses (rootCall (root r) (focus (root r))) (p++l) ++
                     ancestryAddresses (rootCall (root s) (focus (root s))) (p++w),
       z o < n ∧ BornOver o (z o))
    (hNew : ∃ o ∈ ancestryAddresses (rootCall (root r) (focus (root r))) (p++l) ++
                     ancestryAddresses (rootCall (root s) (focus (root s))) (p++w), z o = new)
    (hOld : (∃ i, seed i = old) ∨
      ∃ o ∈ ancestryAddresses (rootCall (root r) (focus (root r))) (p++l) ++
             ancestryAddresses (rootCall (root s) (focus (root s))) (p++w), z o = old) :
    ∃ (S : Skeleton v₀ a b c) (labels : Fin (a+b+c) → Fin n) (tagNew : Fin (a+b+c)),
      S.1 = r ∧ S.2.1 = s ∧
      Decodes (L:=L) S root focus (fun i => (labels i).1) p l w ∧
      PhysicalDecodes S (fun i => physicalFocus (focus (root i))) (fun i => (labels i).1)
        (p.map Subtype.val) (l.map Subtype.val) (w.map Subtype.val) ∧
      (labels tagNew).1 = new ∧
      Fin.addCases seed (fun i => (labels i).1)
        (Fin.cast (by omega : v₀+a+b+c = v₀+(a+b+c)) S.2.2.2) = old := by
  let R := rootCall (L:=L) (os:=os) (root r) (focus (root r))
  let Q := rootCall (L:=L) (os:=os) (root s) (focus (root s))
  let xs := ancestryAddresses R p
  let ys := ancestryAddresses (follow R p) l
  let zs := ancestryAddresses (follow Q p) w
  let AA := ancestryAddresses R (p++l) ++ ancestryAddresses Q (p++w)
  have hR : ancestryAddresses R (p++l) = xs ++ ys := ancestry_append R p l
  have hQ : ancestryAddresses Q (p++w) = ancestryAddresses Q p ++ zs := ancestry_append Q p w
  have hStem' : ancestryAddresses Q p = xs := by
    rcases hStem with he | he
    · simp [Q,xs,R,he]
    · simp [he,ancestryAddresses,xs]
  have hEq (o : Address Root g os L) : o ∈ AA ↔ o ∈ xs++ys++zs := by
    simp only [AA,hR,hQ,hStem',List.mem_append]
    tauto
  have hAux (o : Address Root g os L) (ho : o ∈ AA) :
      (physicalCall o.1).focus.card ≤ 2 ∧ BornOver o (z o) := by
    refine ⟨?_,(hBirth o ho).2⟩
    rcases List.mem_append.mp ho with h|h
    · exact path_slot_card hw hr hp o h
    · exact path_slot_card hw hs hq o h
  obtain ⟨x,hX,hZX⟩ := path_code_from_births R p z
    (fun o ho => hAux o ((hEq o).mpr (List.mem_append_left _ (List.mem_append_left _ ho))))
  obtain ⟨y,hY,hZY⟩ := path_code_from_births (follow R p) l z
    (fun o ho => hAux o ((hEq o).mpr (List.mem_append_left _ (List.mem_append_right _ ho))))
  obtain ⟨w',hW,hZW⟩ := path_code_from_births (follow Q p) w z
    (fun o ho => hAux o ((hEq o).mpr (List.mem_append_right _ ho)))
  have haa := (path_code_length _ _ _ hX).trans ha
  have hbb := (path_code_length _ _ _ hY).trans hb
  have hcc := (path_code_length _ _ _ hW).trans hc
  clear ha hb hc
  subst a b c
  let bits := fun i => (packed x y w' i).1
  let lab := fun i => (packed x y w' i).2
  have hLab (v : Nat) : (∃ i, lab i = v) ↔ ∃ o ∈ AA, z o = v := by
    rw [packed_range]
    rw [List.map_append,List.map_append,hZX,hZY,hZW,← List.map_append,← List.map_append]
    constructor
    · intro hv
      obtain ⟨o,ho,he⟩ := List.mem_map.mp hv
      exact ⟨o,(hEq o).mpr ho,he⟩
    · rintro ⟨o,ho,he⟩
      exact List.mem_map.mpr ⟨o,(hEq o).mp ho,he⟩
  let labels (i : Fin (x.length+y.length+w'.length)) : Fin n :=
    ⟨lab i,by
      obtain ⟨o,ho,he⟩ := (hLab _).mp ⟨i,rfl⟩
      exact he ▸ (hBirth o ho).1⟩
  obtain ⟨iNew,hiNew⟩ := (hLab new).mpr hNew
  obtain ⟨iOld,hiOld⟩ := endpoint_tag_mem seed lab old (hOld.imp id (hLab old).mpr)
  let iO : Fin (v₀+x.length+y.length+w'.length) :=
    Fin.cast (by omega) (finSumFinEquiv iOld)
  let S : Skeleton v₀ x.length y.length w'.length := (r,s,bits,iO)
  have hD : Decodes (L:=L) S root focus lab p l w := by
    obtain ⟨hhX,hhY,hhZ⟩ := packed_splits x y w'
    change PathCode R (makeSegment bits lab 0 x.length _) p ∧
      PathCode (follow R p) (makeSegment bits lab x.length y.length _) l ∧
      PathCode (follow Q p) (makeSegment bits lab (x.length+y.length) w'.length _) w
    rw [hhX,hhY,hhZ]
    exact ⟨hX,hY,hW⟩
  refine ⟨S,labels,iNew,rfl,rfl,hD,actual_decode_erases hw _ _ _ _ _ _ _ hD,hiNew,?_⟩
  have hEqNat : v₀+(x.length+y.length+w'.length) = v₀+x.length+y.length+w'.length := by omega
  change Fin.addCases seed lab (Fin.cast hEqNat.symm iO) = old
  rcases iOld with i | i
  · simpa [iO,finSumFinEquiv,endpointTag,Fin.addCases] using hiOld
  · have hI : Fin.cast hEqNat.symm iO = Fin.natAdd v₀ i := Fin.ext rfl
    rw [hI, Fin.addCases_right]
    exact hiOld

end
end JSP960.BookSingleSurvival.EncodedBudget

