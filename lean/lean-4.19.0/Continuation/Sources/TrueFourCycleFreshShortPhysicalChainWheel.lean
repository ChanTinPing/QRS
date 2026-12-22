module

public import TrueFourCycleFreshShortWheelChart
public import TrueFourCycleIndependentOffFreshActualSpokeLink
public import Mathlib.Data.List.Chain
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

theorem off_fresh_short_real_link_chain_wheel {N r u : ℕ} (G : Graph)
    (L : List (Fin N)) (hLen : L.length=r+3) (hN : L.Nodup)
    (hChain : L.IsChain (fun a b => offFreshPhysicalLink G u a.val b.val))
    (hClose : offFreshPhysicalLink G u
      (L.get (Fin.cast hLen.symm (Fin.last (r+2)))).val
      (L.get (Fin.cast hLen.symm 0)).val) :
    ∃ W : WheelEmbedding N r u,
      (∀ i, W.rim i=L.get (Fin.cast hLen.symm i)) ∧
        wheelRequired W⊆G.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  have hGet (i : ℕ) (hi : i<L.length) :
      (L.get ⟨i,hi⟩).val ≠ u ∧ edge u (L.get ⟨i,hi⟩).val∈G.toFinset := by
    by_cases hj : i + 1 < L.length
    · obtain ⟨_,ha,_,hs,_,_⟩ := List.isChain_iff_getElem.mp hChain i hj
      exact ⟨ha,hs⟩
    · have heq : i=r+2 := by omega
      have hEq : (⟨i,hi⟩ : Fin L.length) = Fin.cast hLen.symm (Fin.last (r+2)) :=
        Fin.ext heq
      rw [hEq]
      exact ⟨hClose.2.1,hClose.2.2.2.1⟩
  apply off_fresh_short_chart_of_nodup_list G L hLen hN
  · intro v hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    rw [←hi]
    exact (hGet i.val i.isLt).1
  · intro v hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    rw [←hi]
    exact (hGet i.val i.isLt).2
  · intro i hi
    exact (List.isChain_iff_getElem.mp hChain i.val (by omega)).2.2.2.2.2
  · exact hClose.2.2.2.2.2

/-- Same-start arms end with the one repeated starting label. Cut that
final copy and use the true final arm step as the closing link. -/
theorem off_fresh_short_real_same_start_closure {N r u : ℕ} (G : Graph)
    (L : List (Fin N)) (hLen : L.length=r+3) (hN : L.Nodup)
    (hClosed : (L++[L.get (Fin.cast hLen.symm 0)]).IsChain
      (fun a b => offFreshPhysicalLink G u a.val b.val)) :
    ∃ W : WheelEmbedding N r u,
      (∀ i, W.rim i=L.get (Fin.cast hLen.symm i)) ∧
        wheelRequired W⊆G.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  have hLast : L.getLast?=some (L.get (Fin.cast hLen.symm (Fin.last (r+2)))) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    have hFin : (⟨L.length-1,by omega⟩ : Fin L.length) =
        Fin.cast hLen.symm (Fin.last (r+2)) := by
      apply Fin.ext
      change L.length-1=r+2
      omega
    change some (L.get ⟨L.length-1,by omega⟩)=_
    rw [hFin]
  have ha := List.isChain_append.mp hClosed
  apply off_fresh_short_real_link_chain_wheel G L hLen hN ha.1
  exact ha.2.2 _ (by rw [hLast]; simp) _ (by simp)

/-- Distinct-start arrows retain both ends. The different-start local
wheel closes with the existing parent rim, not a newly sampled edge. -/
theorem off_fresh_short_real_distinct_start_closure {N r u : ℕ} (G : Graph)
    (L : List (Fin N)) (hLen : L.length=r+3) (hN : L.Nodup)
    (hChain : L.IsChain (fun a b => offFreshPhysicalLink G u a.val b.val))
    (x y : Fin N)
    (hHead : L.get (Fin.cast hLen.symm 0)=x)
    (hLast : L.get (Fin.cast hLen.symm (Fin.last (r+2)))=y)
    (hXY : x.val≠y.val) (hX : x.val≠u) (hY : y.val≠u)
    (hSX : edge u x.val∈G.toFinset) (hSY : edge u y.val∈G.toFinset)
    (hParent : edge x.val y.val∈G.toFinset) :
    ∃ W : WheelEmbedding N r u,
      (∀ i, W.rim i=L.get (Fin.cast hLen.symm i)) ∧
        wheelRequired W⊆G.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  apply off_fresh_short_real_link_chain_wheel G L hLen hN hChain
  rw [hHead,hLast]
  exact ⟨Ne.symm hXY,hY,hX,hSY,hSX,by simpa only [edge_comm y.val x.val] using hParent⟩

end
end JSP960.TrueFourCycle
