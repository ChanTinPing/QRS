module

public import TrueFourCycleRestoreActualCellMean
public import TrueFourCycleAdjacentOccupiedRotation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem restore_native_raw_rotate {n : ℕ} (T : Finset Offer) (g : Graph) (q : ℝ)
    (a b c d : Fin n) :
    nativeRimRestoreTerm T g q b c d a=nativeRimRestoreTerm T g q a b c d := by
  have hCorners : ({b.val,c.val,d.val,a.val}:Finset ℕ)={a.val,b.val,c.val,d.val} := by
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  have hInternal (U : Offer) : nativeRimInternal b c d a U=nativeRimInternal a b c d U := by
    unfold nativeRimInternal
    apply Bool.decide_congr
    rw [hCorners]
  have hOff (r : SuffixRanks T g) :
      nativeRimOffGraph T g b c d a r=nativeRimOffGraph T g a b c d r := by
    unfold nativeRimOffGraph
    simp only [hInternal]
  have hRim (i : Fin 4) : nativeRimEdges b c d a i=nativeRimEdges a b c d (finRotate 4 i) := by
    fin_cases i <;> rfl
  unfold nativeRimRestoreTerm mean
  apply sum_congr rfl
  intro r _
  simp only [terminalRimReadout,nativeRimOffReadout,hOff,hRim]
  rw [Equiv.prod_comp (finRotate 4)
    (fun i=>bit (decide (nativeRimEdges a b c d i∈suffixTerminal T g r))-q)]
  rw [Equiv.prod_comp (finRotate 4)
    (fun i=>bit (decide (nativeRimEdges a b c d i∈nativeRimOffGraph T g a b c d r))-q)]

def restoreOneDiagonalAC (n : ℕ) (g : Graph) (a b c d : Fin n) : ℝ :=
  if edge a.val c.val∈g ∧ edge b.val d.val∉g then
    nativeRimRestoreTerm (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d
  else 0

theorem restore_ordered_raw_axis_split (n : ℕ) (g : Graph) :
    restoreOrderedRaw n g = 2*cycleFold (restoreOneDiagonalAC n g)+restoreDoubleDiagonalRaw n g := by
  let f := restoreOneDiagonalAC n g
  let k (a b c d : Fin n) :=
    if edge a.val c.val∈g ∧ edge b.val d.val∈g then
      nativeRimRestoreTerm (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d
    else 0
  have h (a b c d : Fin n) :
      nativeRimRestoreTerm (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d =
        (f a b c d+f b c d a)+k a b c d := by
    by_cases ha : edge a.val c.val∈g <;> by_cases hb : edge b.val d.val∈g
    · have ha' : edge c.val a.val∈g := by rwa [edge_comm]
      simp [f,k,restoreOneDiagonalAC,ha,hb,ha']
    · have ha' : edge c.val a.val∈g := by rwa [edge_comm]
      simp [f,k,restoreOneDiagonalAC,ha,hb,ha']
    · have ha' : edge c.val a.val∉g := by rwa [edge_comm]
      simp [f,k,restoreOneDiagonalAC,ha,hb,ha',restore_native_raw_rotate]
    · have ha' : edge c.val a.val∉g := by rwa [edge_comm]
      rw [restore_raw_no_diagonal_zero _ _ _ _ _ _ _ ha hb]
      simp [f,k,restoreOneDiagonalAC,ha,hb,ha']
  have hFold : restoreOrderedRaw n g =
      cycleFold (fun a b c d=>(f a b c d+f b c d a)+k a b c d) := by
    unfold restoreOrderedRaw
    exact congrArg cycleFold (funext fun a=>funext fun b=>funext fun c=>funext fun d=>h a b c d)
  have hDouble : restoreDoubleDiagonalRaw n g = cycleFold k := rfl
  calc
    _ = cycleFold (fun a b c d=>(f a b c d+f b c d a)+k a b c d) := hFold
    _ = cycleFold f+cycleFold f+cycleFold k := by
      rw [cycleFold_add,cycleFold_add,cycleFold_rotate f]
    _ = 2*cycleFold f+cycleFold k := by rw [two_mul]
    _ = _ := by rw [hDouble]

end
end JSP960.TrueFourCycle
