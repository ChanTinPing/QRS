module

public import CriticalQueryActualOldOverlapSummation
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : AbstractOrdinalFIFO}

def oldOrdinalTripleCharge (G : SimpleGraph V) [DecidableRel G.Adj] (labels : List V) (d : V)
    (root : I→Fin A.known) (past : I→Finset (Fin A.known)) (i : I) : ℝ :=
  ∑ e∈(past i).offDiag,distinctTriplePayoff G (labels.getD e.1.val d) (labels.getD e.2.val d)
    (labels.getD (root i).val d)

def oldFiveOrdinal (root : I→Fin A.known)
    (s : I×(Fin A.known×Fin A.known)×(Fin A.known×Fin A.known)) : Fin 5→Fin A.known :=
    ![root s.1,s.2.1.1,s.2.1.2,s.2.2.1,s.2.2.2]

omit [Fintype I] [DecidableEq I] in
theorem old_five_ordinal_injective
    (root : I→Fin A.known) (hRoot : Function.Injective root) :
    Function.Injective (oldFiveOrdinal root) := by
  rintro ⟨i,⟨j,k⟩,l,m⟩ ⟨a,⟨b,c⟩,d,e⟩ he
  have h0 : root i=root a := congrFun he 0
  have h1 : j=b := congrFun he 1
  have h2 : k=c := congrFun he 2
  have h3 : l=d := congrFun he 3
  have h4 : m=e := congrFun he 4
  have hi := hRoot h0
  subst a; subst b; subst c; subst d; subst e
  rfl

omit [DecidableEq I] in
theorem old_ordinal_sum_squares_reindex
    (G : SimpleGraph V) [DecidableRel G.Adj] (labels : List V) (d : V)
    (root : I→Fin A.known) (past : I→Finset (Fin A.known)) (hRoot : Function.Injective root) :
    (∑ i,oldOrdinalTripleCharge G labels d root past i^2)=
      ∑ t∈(oldSquareStencilSet (fun i=>(past i).offDiag)).image (oldFiveOrdinal root),
        actualFiveOverlapMoment G labels d t := by
  classical
  let H := fun i (e : Fin A.known×Fin A.known)=>
    distinctTriplePayoff G (labels.getD e.1.val d) (labels.getD e.2.val d) (labels.getD (root i).val d)
  have hE (q : I×(Fin A.known×Fin A.known)×(Fin A.known×Fin A.known)) :
      actualFiveOverlapMoment G labels d (oldFiveOrdinal root q)=H q.1 q.2.1*H q.1 q.2.2 := rfl
  rw [sum_image (fun _ _ _ _ he=>old_five_ordinal_injective root hRoot he)]
  simp only [hE,old_square_stencil_reindex,oldOrdinalTripleCharge]
  apply sum_congr rfl
  intro i _
  simp only [pow_two,sum_mul,mul_sum]
  exact sum_congr rfl (fun j _=>sum_congr rfl (fun k _=>mul_comm _ _))

omit [DecidableEq I] in
theorem actual_frozen_old_overlap_square_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (hF : A=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hCap : ordinalCapInvariant A Wh.cap)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (root : I→Fin A.known) (past : I→Finset (Fin A.known)) (hRoot : Function.Injective root)
    (loss : Path (OrderedArrival W V) n→I→ℝ)
    (hLoss : ∀ w,0<(orderedFixedReferenceCounts G T W n h a).mass w→∀ i,0≤loss w i ∧ loss w i≤oldOrdinalTripleCharge G
      (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))) d root past i) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    pathMean Q (fun w=>∑ i,loss w i^2)≤
      C*((A.known:ℝ)^5*E^2+
        (A.known:ℝ)^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        (A.known:ℝ)^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2) := by
  classical
  dsimp only
  let Q := orderedFixedReferenceCounts G T W n h a
  let labels := fun w=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))
  let C := fun w i=>oldOrdinalTripleCharge G (labels w) d root past i
  let F := (oldSquareStencilSet (fun i=>(past i).offDiag)).image (oldFiveOrdinal root)
  have hS : pathMean Q (fun w=>∑ i,loss w i^2)≤pathMean Q (fun w=>∑ i,C w i^2) := by
    unfold pathMean
    apply sum_le_sum
    intro w _
    by_cases hw : 0<Q.mass w
    · apply mul_le_mul_of_nonneg_left _ (Q.nonneg w)
      apply sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (hLoss w hw i).1 (hLoss w hw i).2 _
    · rw [le_antisymm (not_lt.mp hw) (Q.nonneg w),zero_mul,zero_mul]
  apply hS.trans
  simp only [C,old_ordinal_sum_squares_reindex G _ d root past hRoot,pathMean]
  simp only [mul_sum]
  rw [sum_comm]
  have H := actual_frozen_old_overlap_finite_sum G Wh T W d h n a hL hLen hAct hHalfRoot hHalfChild
    hNoEarlier hF hCap m hMix F
  simpa only [pathMean,F,Q,labels] using H

#print axioms actual_frozen_old_overlap_square_bound
end
end JSP960.CriticalQuery.FixedSample
