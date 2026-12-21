module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- After a common physical birth x on a parent pivot v--w, both
child resources contain x but their other endpoints differ. -/
def longInjectiveChildEndpoints (x v w : V) (i : Fin 2) : Finset V :=
  {x,if i=0 then v else w}

theorem longInjective_same_child_anchors (x v w : V) (hxv : x≠v) (hxw : x≠w)
    (i : Fin 2) :
    (longInjectiveChildEndpoints x v w i∩longInjectiveChildEndpoints x v w i).card=2 := by
  fin_cases i <;> simp [longInjectiveChildEndpoints,hxv,hxw]

theorem longInjective_distinct_child_anchor (x v w : V) (hxv : x≠v) (hxw : x≠w)
    (hvw : v≠w) (i j : Fin 2) (hij : i≠j) :
    longInjectiveChildEndpoints x v w i∩longInjectiveChildEndpoints x v w j={x} := by
  have hEnds : ({x,v}:Finset V)∩{x,w}={x} := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h|h,h'|h'⟩
      · exact h
      · exact h
      · exact h'
      · exact False.elim (hvw (h.symm.trans h'))
    · intro hz
      exact ⟨Or.inl hz,Or.inl hz⟩
  fin_cases i <;> fin_cases j <;>
    simp_all [longInjectiveChildEndpoints,Finset.inter_comm ({x,w}:Finset V) {x,v}]

/-- Four same-focus anchor choices and two different-focus ordered
choices. The single-root case has only two anchors, without this factor. -/
theorem longInjective_nonempty_fork_anchor_count (x v w : V)
    (hxv : x≠v) (hxw : x≠w) (hvw : v≠w) :
    (∑ i : Fin 2,∑ j : Fin 2,
      (longInjectiveChildEndpoints x v w i∩longInjectiveChildEndpoints x v w j).card)=6 := by
  have h01 := longInjective_distinct_child_anchor x v w hxv hxw hvw
    (0:Fin 2) 1 (by decide)
  have h10 := longInjective_distinct_child_anchor x v w hxv hxw hvw
    (1:Fin 2) 0 (by decide)
  simp only [Fin.sum_univ_two,h01,h10,longInjective_same_child_anchors x v w hxv hxw,Finset.card_singleton]
  norm_num

/-- The shape-preserving seam read is a rooted list split, not a
summation over an extra freely chosen edge. Empty arms are permitted. -/
theorem longInjective_link_seam_split {E : Type*} (W : List E) (a b : ℕ)
    (h : W.length=a+1+b) :
    ∃ L seam R, W=L++seam::R ∧ L.length=a ∧ R.length=b := by
  have ha : a<W.length := by omega
  refine ⟨W.take a,W[a],W.drop (a+1),?_,?_,?_⟩
  · calc
      W = W.take a++W.drop a := (List.take_append_drop a W).symm
      _ = _ := by rw [List.drop_eq_getElem_cons ha]
  · simp [List.length_take,Nat.min_eq_left ha.le]
  · rw [List.length_drop,h]
    omega

theorem longInjective_link_seam_unique {E : Type*} (L L' R R' : List E) (s s' : E)
    (hLen : L.length=L'.length) (h : L++s::R=L'++s'::R') :
    L=L' ∧ s=s' ∧ R=R' := by
  have hLeft : L=L' := by
    calc
      L = (L++s::R).take L.length := List.take_left.symm
      _ = (L'++s'::R').take L.length := congrArg (List.take L.length) h
      _ = L' := by rw [hLen,List.take_left]
  subst L'
  have hh : s::R=s'::R' := by
    simpa only [List.drop_left] using congrArg (List.drop L.length) h
  exact ⟨rfl,(List.cons.inj hh).1,(List.cons.inj hh).2⟩

end JSP960.TrueFourCycle
