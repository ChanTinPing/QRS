module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSharedAt
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkPlan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_fork_parent_strict_age
    (A B : List Offer) (k : ℕ) (hA : k≤A.length) (_hB : k≤B.length)
    (hAS : A.Pairwise (fun a b => a.c < b.c)) (hBS : B.Pairwise (fun a b => a.c < b.c))
    (hShared : ∀ j<k,A[j]?=B[j]?)
    (D : DegreeGateForkPlanCode k (A.length-k) (B.length-k))
    (i j : ℕ) (b : Bool) (u v : Offer) :
    (A++B.drop k)[i]?=some u → (A++B.drop k)[j]?=some v →
      degreeGateForkPlan k (A.length-k) (B.length-k) D i=some (j,b) →
        v.c < u.c := by
  intro hu hv hP
  have hLe : k+(A.length-k)=A.length := Nat.add_sub_of_le hA
  have hLen : (A++B.drop k).length = k+(A.length-k)+(B.length-k) := by simp [hLe]
  have hI : i<k+(A.length-k)+(B.length-k) := hLen ▸ (List.getElem?_eq_some_iff.mp hu).choose
  have hAge (L : List Offer) (hL : L.Pairwise (fun a b => a.c < b.c)) (i j : ℕ) (x y : Offer)
      (hx : L[i]?=some x) (hy : L[j]?=some y) (hij : j < i) : y.c<x.c := by
    obtain ⟨hi,hi'⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj,hj'⟩ := List.getElem?_eq_some_iff.mp hy
    have H := List.pairwise_iff_getElem.mp hL j i hj hi hij
    rw [hi',hj'] at H
    exact H
  unfold degreeGateForkPlan at hP
  rw [dite_eq_left hI] at hP
  by_cases hF : i=A.length
  · rw [ite_eq_left (hF.trans hLe.symm)] at hP
    by_cases hK : k=0
    · simp [hK] at hP
    · rw [ite_eq_right hK] at hP
      have hj : k-1=j := congrArg Prod.fst (Option.some.inj hP)
      subst j
      rw [hF,List.getElem?_append_right le_rfl,List.getElem?_drop,Nat.sub_self,add_zero] at hu
      rw [List.getElem?_append_left (by omega),hShared _ (by omega)] at hv
      exact hAge B hBS k (k-1) u v hu hv (by omega)
  · rw [ite_eq_right (fun h=>hF (h.trans hLe))] at hP
    by_cases hI0 : i=0
    · simp [hI0] at hP
    · rw [ite_eq_right hI0] at hP
      have hj : i-1=j := congrArg Prod.fst (Option.some.inj hP)
      subst j
      by_cases hIL : i<A.length
      · rw [List.getElem?_append_left hIL] at hu
        rw [List.getElem?_append_left (by omega)] at hv
        exact hAge A hAS i (i-1) u v hu hv (by omega)
      · rw [List.getElem?_append_right (by omega),List.getElem?_drop] at hu
        rw [List.getElem?_append_right (by omega),List.getElem?_drop] at hv
        exact hAge B hBS _ _ u v hu hv (by omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
