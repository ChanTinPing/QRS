module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section

def offLifetimeTail (ν : Measure ℝ) (t : ℝ) : ℝ := (ν (Ioi t)).toReal

def effectiveDeadlineSet : Option ℝ → Set ℝ
  | none => univ
  | some t => Ioi t

def effectiveDeadlineTail (ν : Measure ℝ) (d : Option ℝ) : ℝ :=
  (ν (effectiveDeadlineSet d)).toReal

def effectiveDeadlineMerge : Option ℝ→Option ℝ→Option ℝ
  | none,r => r
  | l,none => l
  | some x,some y => some (max x y)

theorem effectiveDeadlineSet_merge (l r : Option ℝ) :
    effectiveDeadlineSet (effectiveDeadlineMerge l r)=effectiveDeadlineSet l∩effectiveDeadlineSet r := by
  cases l <;> cases r <;> simp [effectiveDeadlineMerge,effectiveDeadlineSet]

theorem effectiveDeadline_pi_mass {I : Type*} [Fintype I]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (l r : I→Option ℝ) :
    ((Measure.pi ν) {x : I→ℝ | ∀ i, x i∈effectiveDeadlineSet (l i) ∧ x i∈effectiveDeadlineSet (r i)}).toReal
      =∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l i) (r i)) := by
  rw [show {x : I→ℝ | ∀ i,x i∈effectiveDeadlineSet (l i) ∧ x i∈effectiveDeadlineSet (r i)} =
      Set.univ.pi (fun i=>effectiveDeadlineSet (effectiveDeadlineMerge (l i) (r i))) by
    ext x
    simp [effectiveDeadlineSet_merge]]
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem effectiveDeadline_tail_disjoint {μ : Measure ℝ} [IsProbabilityMeasure μ] {l r : Option ℝ}
    (h : l=none∨r=none) :
    effectiveDeadlineTail μ (effectiveDeadlineMerge l r)=effectiveDeadlineTail μ l * effectiveDeadlineTail μ r := by
  rcases h with h|h
  · subst l
    simp [effectiveDeadlineTail,effectiveDeadlineMerge,effectiveDeadlineSet]
  · subst r
    cases l <;> simp [effectiveDeadlineTail,effectiveDeadlineMerge,effectiveDeadlineSet]

theorem effective_deadline_single_shared_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (l r : I→Option ℝ) (j : I) {s t : ℝ}
    (hl : l j=some s) (hr : r j=some t) (hD : ∀ i≠j,l i=none∨r i=none) :
    (∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l i) (r i))) -
      (∏ i,effectiveDeadlineTail (ν i) (l i))*(∏ i,effectiveDeadlineTail (ν i) (r i)) =
      (offLifetimeTail (ν j) (max s t)-offLifetimeTail (ν j) s*offLifetimeTail (ν j) t) *
        ∏ i∈univ.erase j,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l i) (r i)) := by
  classical
  rw [←prod_mul_distrib]
  let f (i : I) := effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l i) (r i))
  let g (i : I) := effectiveDeadlineTail (ν i) (l i)*effectiveDeadlineTail (ν i) (r i)
  have hProd : (∏ i∈univ.erase j,g i)=(∏ i∈univ.erase j,f i) :=
    prod_congr rfl fun i hi=>(effectiveDeadline_tail_disjoint (hD i (ne_of_mem_erase hi))).symm
  change (∏ i,f i)-(∏ i,g i)=_*_
  rw [←prod_erase_mul _ f (mem_univ j),←prod_erase_mul _ g (mem_univ j),hProd]
  dsimp [f,g]
  rw [hl,hr]
  simp [effectiveDeadlineTail,effectiveDeadlineMerge,effectiveDeadlineSet,offLifetimeTail]
  ring

#print axioms effective_deadline_single_shared_covariance
end
end JSP960.TrueFourCycle
