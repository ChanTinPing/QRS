module

public import TrueFourCycleEffectiveDeadlineRectangle
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
noncomputable section

/-- Under the condition that the candidate winner's two exterior arms
are alive at x, the two earlier competitors depend on their own separate
seed lives and the SAME exterior spoke. The candidate's own seed event
is handled independently, outside this three-coordinate cylinder. -/
def effectiveTetraEarlierLeft (x y : ℝ) : Set (ℝ×ℝ×ℝ) :=
  if y<x then Ioi y ×ˢ ((univ : Set ℝ) ×ˢ Ioi y) else ∅

def effectiveTetraEarlierRight (x z : ℝ) : Set (ℝ×ℝ×ℝ) :=
  if z<x then (univ : Set ℝ) ×ˢ (Ioi z ×ˢ Ioi z) else ∅

theorem effective_proxy_tetra_winner_cylinder
    (S T P : Measure ℝ) [IsProbabilityMeasure S] [IsProbabilityMeasure T] [IsProbabilityMeasure P]
    (x y z : ℝ) :
    let μ := S.prod (T.prod P)
    let A := effectiveTetraEarlierLeft x y
    let B := effectiveTetraEarlierRight x z
    let L := if y<x then offLifetimeTail S y*offLifetimeTail P y else 0
    let R := if z<x then offLifetimeTail T z*offLifetimeTail P z else 0
    let K := if y<x ∧ z<x then offLifetimeTail S y*offLifetimeTail T z*offLifetimeTail P (max y z) else 0
    μ.real (A∪B)ᶜ=1-L-R+K := by
  intro μ A B L R K
  have hA : MeasurableSet A := by
    unfold A effectiveTetraEarlierLeft
    split
    · exact measurableSet_Ioi.prod (MeasurableSet.univ.prod measurableSet_Ioi)
    · exact MeasurableSet.empty
  have hB : MeasurableSet B := by
    unfold B effectiveTetraEarlierRight
    split
    · exact MeasurableSet.univ.prod (measurableSet_Ioi.prod measurableSet_Ioi)
    · exact MeasurableSet.empty
  have hL : μ.real A=L := by
    unfold μ A L effectiveTetraEarlierLeft
    split <;> simp [measureReal_prod_prod,offLifetimeTail,Measure.real]
  have hR : μ.real B=R := by
    unfold μ B R effectiveTetraEarlierRight
    split <;> simp [measureReal_prod_prod,offLifetimeTail,Measure.real]
  have hK : μ.real (A∩B)=K := by
    by_cases hy : y<x <;> by_cases hz : z<x
    · have hI : A∩B=(Ioi y) ×ˢ ((Ioi z) ×ˢ Ioi (max y z)) := by
        ext ⟨a,b,c⟩
        simp [A,B,effectiveTetraEarlierLeft,effectiveTetraEarlierRight,hy,hz,max_lt_iff]
        tauto
      rw [hI]
      simp [μ,K,hy,hz,measureReal_prod_prod,offLifetimeTail,Measure.real]
      ring
    · simp [B,K,effectiveTetraEarlierRight,hy,hz]
    · simp [A,K,effectiveTetraEarlierLeft,hy,hz]
    · simp [A,K,effectiveTetraEarlierLeft,hy,hz]
  have EU := measureReal_union_add_inter (μ:=μ) (s:=A) hB
  have EC := measureReal_compl (μ:=μ) (hA.union hB)
  have E1 : μ.real univ=1 := by
    change (μ univ).toReal=1
    simp
  linarith only [EU,EC,E1,hL,hR,hK]

#print axioms effective_proxy_tetra_winner_cylinder
end
end JSP960.TrueFourCycle

