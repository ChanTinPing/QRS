module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedInducedAllLengths
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedInducedBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Whole-array induced correction with the absolute value outside
all signed retained lengths at a fixed occupied endpoint. The two
positive exceptions are disjoint and may be paid lengthwise. -/
theorem effective_proxy_signed_whole_induced_correction
    {g : Graph} {D : ℝ} (u : GraphVertex g) (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (S : Finset ℕ)
    (F : ∀ L : ℕ,(Fin (L-2+3)→effectivePhysicalSpoke g u)→ℝ)
    (hZero : ∀ L∈S,∀ w,(∃ j : Fin (L-2+2),
      effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F L w=0) :
    let I := effectivePhysicalSpoke g u
    let M := fun x y=>D*effectivePhysicalLink g u D x y
    let P (L : ℕ) (x y : I) := {w : Fin (L-2+3)→I // w 0=x ∧ w (Fin.last (L-2+2))=y}
    let V (x y : I) :=
      ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,F L w.val
    let A (x y : I) := ∑ L∈S,∑ w : P L x y,F L w.val
    let Repeat (L : ℕ) (x y : I) :=
      ∑ w : P L x y,if ¬Function.Injective w.val then |F L w.val| else 0
    let Chord (L : ℕ) (x y : I) :=
      ∑ w : P L x y,if Function.Injective w.val ∧ ¬effectiveProxyWordInduced u hSort w.val
        then |F L w.val| else 0
    effectiveOccupiedAbs M V ≤ effectiveOccupiedAbs M A+
      (∑ L∈S,∑ x : I,∑ y : I,M y x*Repeat L x y)+
      (∑ L∈S,∑ x : I,∑ y : I,M y x*Chord L x y) := by
  classical
  intro I M P V A Repeat Chord
  let W (x y : I) := ∑ L∈S,∑ w : P L x y,
    if effectiveProxyWordInduced u hSort w.val then F L w.val else 0
  have hEq : effectiveOccupiedAbs M V=effectiveOccupiedAbs M W :=
    effective_proxy_signed_induced_all_lengths u hSort S F hZero
  rw [hEq]
  have hPt (x y : I) : |W x y|≤|A x y|+
      (∑ L∈S,Repeat L x y)+(∑ L∈S,Chord L x y) := by
    have hR (L : ℕ) :
        |(∑ w : P L x y,if effectiveProxyWordInduced u hSort w.val then F L w.val else 0)-
          (∑ w : P L x y,F L w.val)| ≤ Repeat L x y+Chord L x y := by
      rw [←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold Repeat Chord
      rw [←sum_add_distrib]
      refine sum_le_sum fun w _=>?_
      by_cases hI : effectiveProxyWordInduced u hSort w.val
      · have hInj : Function.Injective w.val := hI.choose
        simp [hI,hInj]
      · by_cases hInj : Function.Injective w.val <;> simp [hI,hInj]
    have hSum : |W x y-A x y|≤(∑ L∈S,Repeat L x y)+(∑ L∈S,Chord L x y) := by
      unfold A W
      rw [←sum_sub_distrib,←sum_add_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L _=>hR L)
    have H := abs_add_le (A x y) (W x y-A x y)
    rw [show A x y+(W x y-A x y)=W x y by ring] at H
    exact (H.trans (add_le_add_right hSum _)).trans_eq (by ring)
  have hM (x y : I) : 0≤M x y :=
    mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le x y)
  have hSym (x y : I) : M x y=M y x := by unfold M;rw [effective_physical_link_symmetric g u D x y]
  have hRoll (B : ℕ→I→I→ℝ) :
      (∑ x : I,∑ y : I,M x y*(∑ L∈S,B L x y)) =
      ∑ L∈S,∑ x : I,∑ y : I,M y x*B L x y := by
    simp only [mul_sum]
    calc
      _ = ∑ x : I,∑ L∈S,∑ y : I,M x y*B L x y :=
        sum_congr rfl fun x _=>sum_comm
      _ = ∑ L∈S,∑ x : I,∑ y : I,M x y*B L x y := sum_comm
      _ = _ := sum_congr rfl fun L _=>sum_congr rfl fun x _=>sum_congr rfl fun y _=>by rw [hSym x y]
  calc
    _ ≤ ∑ x : I,∑ y : I,M x y*(|A x y|+(∑ L∈S,Repeat L x y)+(∑ L∈S,Chord L x y)) :=
      sum_le_sum fun x _=>sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (hPt x y) (hM x y)
    _ = _ := by
      unfold effectiveOccupiedAbs
      simp only [mul_add,sum_add_distrib,hRoll]
      rfl

#print axioms effective_proxy_signed_whole_induced_correction
end
end JSP960.TrueFourCycle
