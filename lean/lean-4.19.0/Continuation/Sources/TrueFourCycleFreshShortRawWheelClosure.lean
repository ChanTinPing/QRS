module

public import TrueFourCycleFreshShortActualAtlasJoin
public import Mathlib.Data.List.OfFn
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

def offFreshShortWheelRead {N r u : ℕ} (W : WheelEmbedding N r u) : List ℕ :=
  List.ofFn (fun i => (W.rim i).val)

private theorem off_fresh_short_exact_rim_readback {N r u : ℕ}
    (W : WheelEmbedding N r u) (R : List (Fin N)) (L : List ℕ)
    (hRL : R.length=r+3) (hRead : R.map Fin.val=L)
    (hW : ∀ i,W.rim i = R.get (Fin.cast hRL.symm i)) :
    offFreshShortWheelRead W=L := by
  rw [←hRead]
  unfold offFreshShortWheelRead
  apply List.ext_getElem
  · simp [hRL]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map]
    rw [hW]
    rfl

theorem off_fresh_short_raw_same_start_wheel {N r u : ℕ} (G : Graph)
    (L : List ℕ) (hLen : L.length=r+3) (hN : L.Nodup)
    (hBound : ∀ v∈L,v<N)
    (x : ℕ) (hHead : L.head?=some x)
    (hClosed : (L++[x]).IsChain (offFreshPhysicalLink G u)) :
    ∃ W : WheelEmbedding N r u,
      offFreshShortWheelRead W=L ∧
      wheelRequired W⊆G.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  let R := offFreshBoundedRim N L hBound
  have hRead : R.map Fin.val=L := off_fresh_bounded_rim_readback N L hBound
  have hRL : R.length=r+3 := (off_fresh_bounded_rim_len N L hBound).trans hLen
  have hRN : R.Nodup := off_fresh_bounded_rim_nodup N L hBound hN
  let a := R.get (Fin.cast hRL.symm 0)
  have ha : a.val=x := by
    have ha' : R.head?=some a := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      rfl
    have hM := congrArg List.head? hRead
    rw [List.head?_map,ha',hHead] at hM
    exact Option.some.inj hM
  have hLink : (R++[a]).IsChain (fun a b=>offFreshPhysicalLink G u a.val b.val) := by
    apply (List.isChain_map Fin.val).mp
    rw [List.map_append,hRead,List.map_singleton,ha]
    exact hClosed
  obtain ⟨W,hRim,hW,hCard⟩ := off_fresh_short_real_same_start_closure G R hRL hRN hLink
  exact ⟨W,off_fresh_short_exact_rim_readback W R L hRL hRead hRim,hW,hCard⟩

theorem off_fresh_short_raw_distinct_start_wheel {N r u : ℕ} (G : Graph)
    (L : List ℕ) (hLen : L.length=r+3) (hN : L.Nodup)
    (hBound : ∀ v∈L,v<N)
    (x y : ℕ) (hHead : L.head?=some x) (hLast : L.getLast?=some y)
    (hChain : L.IsChain (offFreshPhysicalLink G u))
    (hXY : x≠y) (hX : x≠u) (hY : y≠u)
    (hSX : edge u x∈G.toFinset) (hSY : edge u y∈G.toFinset)
    (hParent : edge x y∈G.toFinset) :
    ∃ W : WheelEmbedding N r u,
      offFreshShortWheelRead W=L ∧
      wheelRequired W⊆G.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  let R := offFreshBoundedRim N L hBound
  have hRead : R.map Fin.val=L := off_fresh_bounded_rim_readback N L hBound
  have hRL : R.length=r+3 := (off_fresh_bounded_rim_len N L hBound).trans hLen
  let a := R.get (Fin.cast hRL.symm 0)
  let b := R.get (Fin.cast hRL.symm (Fin.last (r+2)))
  have ha : a.val=x := by
    have har : R.head?=some a := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      rfl
    have h := congrArg List.head? hRead
    rw [List.head?_map,har,hHead] at h
    exact Option.some.inj h
  have hb : b.val=y := by
    have hbr : R.getLast?=some b := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      have hFin : (⟨R.length-1,by omega⟩ : Fin R.length) =
          Fin.cast hRL.symm (Fin.last (r+2)) := by
        apply Fin.ext
        change R.length-1=r+2
        omega
      change some (R.get ⟨R.length-1,by omega⟩)=_
      rw [hFin]
    have h := congrArg List.getLast? hRead
    rw [List.getLast?_map,hbr,hLast] at h
    exact Option.some.inj h
  have hLink := off_fresh_bounded_rim_physical_chain N G u L hBound hChain
  have hRN := off_fresh_bounded_rim_nodup N L hBound hN
  obtain ⟨W,hRim,hW,hCard⟩ := off_fresh_short_real_distinct_start_closure G R hRL hRN hLink
    a b rfl rfl (by rw [ha,hb]; exact hXY) (by rwa [ha]) (by rwa [hb])
    (by rwa [ha]) (by rwa [hb]) (by rwa [ha,hb])
  exact ⟨W,off_fresh_short_exact_rim_readback W R L hRL hRead hRim,hW,hCard⟩

end
end JSP960.TrueFourCycle
