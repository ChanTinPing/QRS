module

public import BookPrivateCavitySameMReservoirFourier
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem colorChar_symmDiff (S T : Finset V) (s : V→Bool) :
    colorChar (symmDiff S T) s=colorChar S s*colorChar T s := by
  have hST : Disjoint (S \ T) (T \ S) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hSI : Disjoint (S \ T) (S ∩ T) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hTI : Disjoint (T \ S) (S ∩ T) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).1
  have hT : (T \ S)∪(S∩T)=T := by rw [Finset.inter_comm S T]; exact Finset.sdiff_union_inter _ _
  have hS : (S \ T)∪(S∩T)=S := Finset.sdiff_union_inter _ _
  have hS' : colorChar S s=colorChar (S \ T) s*colorChar (S∩T) s := by
    conv_lhs => rw [←hS]
    exact Finset.prod_union hSI
  have hT' : colorChar T s=colorChar (T \ S) s*colorChar (S∩T) s := by
    conv_lhs => rw [←hT]
    exact Finset.prod_union hTI
  change colorChar ((S \ T) ∪ (T \ S)) s=_
  calc
    _ = colorChar (S \ T) s*colorChar (T \ S) s := Finset.prod_union hST
    _ = _ := by
      rw [hS',hT']
      have h := colorChar_sq (S∩T) s
      calc
        _ = (colorChar (S \ T) s*colorChar (T \ S) s)*1 := by ring
        _ = (colorChar (S \ T) s*colorChar (T \ S) s)*(colorChar (S∩T) s)^2 := by rw [h]
        _ = _ := by ring

def incidenceBoundary (endpoints : E→Finset V) (S : Finset E) : Finset V :=
  Finset.fold symmDiff ∅ endpoints S

theorem incidenceBoundary_toggle (endpoints : E→Finset V) (s : V→Bool) (S : Finset E) :
    colorChar (incidenceBoundary endpoints S) s=∏ e∈S,colorChar (endpoints e) s := by
  induction S using Finset.induction_on with
  | empty => simp [incidenceBoundary,colorChar]
  | insert e S he ih =>
      unfold incidenceBoundary at ih ⊢
      rw [Finset.fold_insert he,colorChar_symmDiff,ih,Finset.prod_insert he]

theorem incidenceBoundary_endpoint_pair (u v : V) (h : u≠v) (s : V→Bool) :
    colorChar ({u,v} : Finset V) s=boolSign (s u)*boolSign (s v) := by
  simp [colorChar,Finset.prod_insert,h]

noncomputable def signActivity {R : Type*} [CommRing R] (endpoints : E→Finset V) (s : V→Bool)
    (z : E→R) (e : E) : R :=
  z e * ∏ v∈endpoints e,if s v then 1 else -1

theorem incidenceParityWalsh_eq_signedTerms (endpoints : E→Finset V)
    (z : E→ℝ) (s : V→Bool) (P : Finset (Finset E)) :
    parityWalsh P (incidenceBoundary endpoints) (fun I => ∏ e∈I,z e) s =
      ∑ I∈P,∏ e∈I,signActivity endpoints s z e := by
  unfold parityWalsh signActivity
  apply Finset.sum_congr rfl
  intro I _
  rw [incidenceBoundary_toggle,Finset.prod_mul_distrib]
  rfl

end JSP960.BookPrivateCavity.SameM.Reservoir
