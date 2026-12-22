module

public import CriticalQueryTrueResidualForestNativeEarChart
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_ear_polygon_arc_chart (G : SimpleGraph V)
    (n : ℕ) [NeZero n] (e : Fin n↪V) (a : Fin n) (l : List V)
    (hE : ∀ x y,G.Adj (e x) (e y)→y=x+1 ∨ y=x-1)
    (hAll : ∀ x∈l,∃ i,e i=x) (hN : (e a::l).Nodup)
    (hC : List.IsChain G.Adj (e a::l)) :
    ∃ (d : Bool) (t : List (Fin n)),
      t.map e=l ∧ t.length<n ∧
      List.IsChain (fun x y=>y=forestPolygonDirection n d x) (a::t) := by
  classical
  let u := Function.invFun e
  have he (x : V) (hx : ∃ i,e i=x) : e (u x)=x := by
    exact Function.invFun_eq ⟨_,hx.choose_spec⟩
  let t := l.map u
  have ht : t.map e=l := by
    unfold t
    rw [List.map_map]
    simpa only [List.map_id] using! (List.map_congr_left (g:=id) (fun x hx=>he x (hAll x hx)))
  have hh : (a::t).map e=e a::l := by simp [ht]
  have hN' : (a::t).Nodup := List.Nodup.of_map e (hh.symm ▸ hN)
  have hn : t.length<n := by
    have hb := List.toFinset_card_of_nodup hN'
    have hc := card_le_univ (a::t).toFinset
    rw [hb,List.length_cons,Fintype.card_fin] at hc
    omega
  have hCh : List.IsChain (fun x y=>y=x+1 ∨ y=x-1) (a::t) := by
    rw [←hh,List.isChain_iff_getElem] at hC
    rw [List.isChain_iff_getElem]
    intro j hj
    have h := hC j (by simpa only [List.length_map] using hj)
    simp only [List.getElem_map] at h
    exact hE _ _ h
  generalize hT : t=t' at ht hn hCh hN'
  cases t' with
  | nil => exact ⟨true,[],ht,hn,by simp⟩
  | cons b L =>
    rcases (List.isChain_cons_cons.mp hCh).1 with hf|hb
    · refine ⟨true,b::L,ht,hn,?_⟩
      change List.IsChain (fun x y=>y=(if true then Equiv.addRight (1:Fin n)
        else (Equiv.addRight (1:Fin n)).symm) x) (a::b::L)
      simpa only [ite_true] using forest_polygon_directed_chain (Equiv.addRight (1:Fin n)) a b L
        hf hN' (by simpa only [Equiv.addRight_symm_apply,sub_eq_add_neg] using! hCh)
    · refine ⟨false,b::L,ht,hn,?_⟩
      simpa only [forestPolygonDirection,Bool.false_eq_true,ite_false] using
        forest_polygon_directed_chain_reverse (Equiv.addRight (1:Fin n)) a b L
          (by simpa only [Equiv.addRight_symm_apply,sub_eq_add_neg] using hb) hN'
          (by simpa only [Equiv.addRight_symm_apply,sub_eq_add_neg] using! hCh)

#print axioms forest_ear_polygon_arc_chart
end
end JSP960.CriticalQuery.FixedSample
