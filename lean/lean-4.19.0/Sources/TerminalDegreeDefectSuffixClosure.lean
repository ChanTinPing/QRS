module

public import TerminalDegreeRootedParentCharges
public import Mathlib.Logic.Relation
@[expose] public section

/-!
# A long internal extra has no bad proper rooted quotient

If a proper retained subset were to keep the extra edge and lose no
ordinary parent incidence, it would contain both late defect marks and
be backward closed. Every retained birth lies on one of their two
ancestries, so the subset would have to be the whole suffix. This covers
an old mark in the frozen boundary as well as a genuine two-arm suffix.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation
noncomputable section

def degreeLateParent (p q : ℕ→Option ℕ) (i j : ℕ) : Prop :=
  p i=some j ∨ q i=some j

theorem degree_late_parent_closed
    (p q : ℕ→Option ℕ) (F : Finset ℕ)
    (hClose : ∀ i∈F,∀ j,degreeLateParent p q i j→j∈F)
    {i j : ℕ} (hi : i∈F) (hij : ReflTransGen (degreeLateParent p q) i j) :
    j∈F := by
  induction hij with
  | refl => exact hi
  | tail _ hpart hI => exact hClose _ hI _ hpart

/-- The extra edge is counted separately and retained only if both its
endpoints that lie in the suffix are retained. Boundary endpoints are
encoded by `none` and are already frozen. -/
theorem degree_long_internal_defect_quotient
    (S F : Finset ℕ) (hF : F⊆S) (hProper : F≠S)
    (p q : ℕ→Option ℕ) (z y : Option ℕ)
    (hReach : ∀ i∈S,∃ j, (z=some j ∨ y=some j) ∧ ReflTransGen (degreeLateParent p q) j i) :
    (∑ i∈F,(degreeParentCharge F (p i)+degreeParentCharge F (q i)))+
      degreeParentCharge F z*degreeParentCharge F y≤2*F.card := by
  classical
  let a := fun i=>degreeParentCharge F (p i)+degreeParentCharge F (q i)
  have hSum : (∑ i∈F,a i)≤2*F.card := by
    calc
      _≤∑ _i∈F,2 := sum_le_sum (fun i _=>
        Nat.add_le_add (degree_incidence_at_most_one F (p i)) (degree_incidence_at_most_one F (q i)))
      _=_ := by simp [mul_comm]
  let extra := degreeParentCharge F z*degreeParentCharge F y
  have he1 : extra≤1 := by
    simpa only [one_mul] using Nat.mul_le_mul (degree_incidence_at_most_one F z) (degree_incidence_at_most_one F y)
  change (∑ i∈F,a i)+extra≤_
  by_contra! hBad
  have hextra : extra=1 := by omega
  have hFull : (∑ i∈F,a i)=2*F.card := by omega
  have hA (i : ℕ) (hi : i∈F) : a i=2 := by
    have hO : a i≤2 :=
      Nat.add_le_add (degree_incidence_at_most_one F (p i)) (degree_incidence_at_most_one F (q i))
    by_contra hc
    have hOne : a i≤1 := by omega
    have hTail : (∑ j∈F.erase i,a j)≤2*(F.erase i).card := by
      calc
        _≤∑ _j∈F.erase i,2:=sum_le_sum (fun j _=>
          Nat.add_le_add (degree_incidence_at_most_one F (p j)) (degree_incidence_at_most_one F (q j)))
        _=_:=by simp [mul_comm]
    have hs := sum_erase_add (s:=F) (f:=a) hi
    have hn := card_erase_add_one hi
    omega
  have hCloser (i : ℕ) (hi : i∈F) (j : ℕ) (hji : degreeLateParent p q i j) : j∈F := by
    have ha := hA i hi
    change degreeParentCharge F (p i)+degreeParentCharge F (q i)=2 at ha
    by_contra hj
    rcases hji with hh|hh
    · have hRest := degree_incidence_at_most_one F (q i)
      have hz : degreeParentCharge F (p i)=0 := by rw [hh]; simp [degreeParentCharge,hj]
      rw [hz] at ha
      omega
    · have hRest := degree_incidence_at_most_one F (p i)
      have hz : degreeParentCharge F (q i)=0 := by rw [hh]; simp [degreeParentCharge,hj]
      rw [hz] at ha
      omega
  apply hProper
  apply Subset.antisymm hF
  intro i hi
  obtain ⟨j,hmark,hpath⟩:=hReach i hi
  have hJ : j∈F := by
    by_cases hj : j∈F
    · exact hj
    · exfalso
      rcases hmark with hh|hh
      · have hz : degreeParentCharge F z=0 := by rw [hh]; simp [degreeParentCharge,hj]
        exact zero_ne_one (by simpa only [extra,hz,zero_mul] using hextra)
      · have hz : degreeParentCharge F y=0 := by rw [hh]; simp [degreeParentCharge,hj]
        exact zero_ne_one (by simpa only [extra,hz,mul_zero] using hextra)
  exact degree_late_parent_closed p q F hCloser hJ hpath

#print axioms degree_long_internal_defect_quotient
end
end JSP960.TerminalDegreeAdaptive
