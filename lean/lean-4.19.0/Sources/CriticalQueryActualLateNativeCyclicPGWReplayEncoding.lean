module

public import CriticalQueryActualLateNativeCyclicPGWChildPermutation
public import CriticalQueryActualLateNativeCyclicPGWIndexChildren
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V Ω O : Type*} [DecidableEq V]

/-- The exact combinatorial output of a successful labelled history.
Only the order of the roots and of the already identified child sets
can vary across histories carrying the same labelled graph. -/
structure NativePgwReplayData (S : Finset V) (B : V→Finset V) where
  roots : List V
  rows : List (V×List V)
  hFIFO : nativePgwFifoRows rows roots
  hParentSet : (rows.map Prod.fst).toFinset=S
  hParentNodup : (rows.map Prod.fst).Nodup
  hChildSet : ∀ x ys,(x,ys)∈rows→ys.toFinset=B x
  hChildNodup : ∀ x ys,(x,ys)∈rows→ys.Nodup

namespace NativePgwReplayData
variable {S : Finset V} {B : V→Finset V}

theorem exists_row (D : NativePgwReplayData S B) (x : ↥S) : ∃ ys,(x.val,ys)∈D.rows := by
  have hM : x.val∈D.rows.map Prod.fst := List.mem_toFinset.mp (D.hParentSet.symm ▸ x.property)
  obtain ⟨⟨a,b⟩,hMem,h⟩ := List.mem_map.mp hM
  change a=x.val at h
  exact ⟨b,h ▸ hMem⟩

def rowChildren (D : NativePgwReplayData S B) (x : ↥S) : List V := (D.exists_row x).choose

theorem rowChildren_mem (D : NativePgwReplayData S B) (x : ↥S) :
    (x.val,D.rowChildren x)∈D.rows := (D.exists_row x).choose_spec

theorem rowChildren_eq (D : NativePgwReplayData S B) (x : ↥S) (ys : List V)
    (h : (x.val,ys)∈D.rows) : ys=D.rowChildren x := by
  exact congrArg Prod.snd (native_pgw_unique_row_at_parent D.rows D.hParentNodup h
    (D.rowChildren_mem x) rfl)

def childCode (D : NativePgwReplayData S B) : nativePgwDecorationCode S (fun x=>(B x).card) :=
  fun x=>nativePgwChildOrder (B x.val) (D.rowChildren x)
    (D.hChildNodup _ _ (D.rowChildren_mem x)) (D.hChildSet _ _ (D.rowChildren_mem x))

theorem rows_eq_of_childCode (D E : NativePgwReplayData S B) (hQ : D.roots=E.roots)
    (hc : D.childCode=E.childCode) : D.rows=E.rows := by
  let f (x : V) : List V := if hx : x∈S then D.rowChildren ⟨x,hx⟩ else []
  have he (x : ↥S) : D.rowChildren x=E.rowChildren x :=
    native_pgw_child_order_injective _ _ _ _ _ _ _ (congrFun hc x)
  have hMem (A : NativePgwReplayData S B) (x : V) (ys : List V) (h : (x,ys)∈A.rows) : x∈S := by
    rw [←A.hParentSet,List.mem_toFinset]
    exact List.mem_map.mpr ⟨(x,ys),h,rfl⟩
  apply native_pgw_fifo_same_child_orders f D.rows E.rows D.roots D.hFIFO (hQ.symm ▸ E.hFIFO)
  · intro x ys h
    have hx := hMem D x ys h
    unfold f
    rw [dite_eq_left hx]
    exact D.rowChildren_eq ⟨x,hx⟩ ys h
  · intro x ys h
    have hx := hMem E x ys h
    unfold f
    rw [dite_eq_left hx,he]
    exact E.rowChildren_eq ⟨x,hx⟩ ys h

theorem row_count (D : NativePgwReplayData S B) : D.rows.length=S.card := by
  have h := congrArg Finset.card D.hParentSet
  rw [List.toFinset_card_of_nodup D.hParentNodup,List.length_map] at h
  exact h

theorem row_child_sizes (D : NativePgwReplayData S B) :
    (nativePgwFifoCountList D.rows).sum=S.card-D.roots.length := by
  have h := (native_pgw_fifo_conservation D.rows D.roots D.hFIFO).1
  rw [D.row_count] at h
  omega

theorem row_child_factorials (D : NativePgwReplayData S B) :
    ((nativePgwFifoCountList D.rows).map (fun x=>(x.factorial:ℝ))).prod =
      ∏ x∈S,(((B x).card).factorial:ℝ) := by
  have hmap : (nativePgwFifoCountList D.rows).map (fun x=>(x.factorial:ℝ)) =
      (D.rows.map Prod.fst).map (fun x=>(((B x).card).factorial:ℝ)) := by
    unfold nativePgwFifoCountList
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨x,ys⟩ h
    have he : ys.length=(B x).card := by
      rw [←D.hChildSet x ys h,List.toFinset_card_of_nodup (D.hChildNodup x ys h)]
    simp only [Function.comp_apply,he]
  rw [hmap]
  exact (List.prod_toFinset _ D.hParentNodup).symm.trans
    (congrArg (fun m : Finset V=>∏ x∈m,(((B x).card).factorial:ℝ)) D.hParentSet)

end NativePgwReplayData

def nativePgwReplayCode {S : Finset V} {B : V→Finset V} (D : Ω→NativePgwReplayData S B)
    (rootCode : Ω→O)
    (hOrder : ∀ a b,rootCode a=rootCode b→(D a).roots=(D b).roots)
    (hComplete : ∀ a b,(D a).roots=(D b).roots→(D a).rows=(D b).rows→a=b) :
    Ω↪O×nativePgwDecorationCode S (fun x=>(B x).card) :=
  ⟨fun a=>(rootCode a,(D a).childCode),fun a b h=>
    have hQ := hOrder a b (congrArg Prod.fst h)
    hComplete a b hQ ((D a).rows_eq_of_childCode (D b) hQ (congrArg Prod.snd h))⟩

#print axioms NativePgwReplayData.rows_eq_of_childCode
#print axioms NativePgwReplayData.row_child_factorials
end
end JSP960.CriticalQuery.FixedSample

