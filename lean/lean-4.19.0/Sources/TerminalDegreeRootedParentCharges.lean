module

public import TerminalDegreeMarkedSpreadScale
@[expose] public section

/-! Every retained free birth pays its actual two backward incidences
or fewer. At the rooted marker, only incidences to genuinely free
included parents count. A missing predecessor removes one incidence
from the correct term even when its child is itself a frozen root. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section

def degreeParentCharge (F : Finset ℕ) (p : Option ℕ) : ℕ :=
  match p with
  | none => 1
  | some j => if j∈F then 1 else 0

def degreeMarkedParentCharge (F : Finset ℕ) (p : Option ℕ) : ℕ :=
  match p with
  | none => 0
  | some j => if j∈F then 1 else 0

def degreeBoundaryCharge (p : Option ℕ) : ℕ :=
  if p=none then 1 else 0

theorem degree_incidence_at_most_one (F : Finset ℕ) (p : Option ℕ) :
    degreeParentCharge F p≤1 := by
  cases p with
  | none => simp [degreeParentCharge]
  | some j => by_cases h : j∈F <;> simp [degreeParentCharge,h]

theorem degree_marked_boundary_at_most_one (F : Finset ℕ) (p : Option ℕ) :
    degreeMarkedParentCharge F p+degreeBoundaryCharge p≤1 := by
  cases p with
  | none => simp [degreeMarkedParentCharge,degreeBoundaryCharge]
  | some j => by_cases h : j∈F <;> simp [degreeMarkedParentCharge,degreeBoundaryCharge,h]

theorem degree_long_rooted_parent_charge {L : ℕ} (hL : 0<L) (F : Finset ℕ)
    (hF : F⊆range L) (hProper : F≠range L)
    (p r : ℕ→Option ℕ)
    (hPrev : ∀ j∈insert L F,0<j→p j=some (j-1) ∨ r j=some (j-1)) :
    (∑ i∈F,(degreeParentCharge F (p i)+degreeParentCharge F (r i)))+
      (degreeMarkedParentCharge F (p L)+degreeMarkedParentCharge F (r L)) ≤
      2*F.card+1-(degreeBoundaryCharge (p L)+degreeBoundaryCharge (r L)) := by
  classical
  let δ := degreeBoundaryCharge (p L)+degreeBoundaryCharge (r L)
  let b := fun j=>if j=L then degreeMarkedParentCharge F (p j)+degreeMarkedParentCharge F (r j)
        else degreeParentCharge F (p j)+degreeParentCharge F (r j)
  have hδ : δ≤1 := by
    rcases hPrev L (mem_insert_self _ _) hL with hh|hh
    · simp only [δ,hh,degreeBoundaryCharge,Option.some_ne_none,ite_false,zero_add]
      split <;> decide
    · simp only [δ,hh,degreeBoundaryCharge,Option.some_ne_none,ite_false,add_zero]
      split <;> decide
  have hB (j : ℕ) (hj : j∈F) : b j≤2 := by
    have hne : j≠L := Nat.ne_of_lt (mem_range.mp (hF hj))
    simpa only [b,ite_eq_right hne] using
      Nat.add_le_add (degree_incidence_at_most_one F (p j)) (degree_incidence_at_most_one F (r j))
  have hLast : b L≤2-δ := by
    have h1 := degree_marked_boundary_at_most_one F (p L)
    have h2 := degree_marked_boundary_at_most_one F (r L)
    simp only [b,ite_eq_left rfl,δ]
    omega
  have hDrop (j : ℕ) (hj : j∈F) (hj0 : 0<j) (hMissing : j-1∉F) : b j≤1 := by
    have hne : j≠L := Nat.ne_of_lt (mem_range.mp (hF hj))
    rcases hPrev j (mem_insert_of_mem hj) hj0 with hh|hh
    · simpa [b,hne,hh,degreeParentCharge,hMissing] using degree_incidence_at_most_one F (r j)
    · simpa [b,hne,hh,degreeParentCharge,hMissing] using degree_incidence_at_most_one F (p j)
  have hDropLast (hL0 : 0<L) (hMissing : L-1∉F) : b L≤1-δ := by
    rcases hPrev L (mem_insert_self _ _) hL0 with hh|hh
    · have h1 := degree_marked_boundary_at_most_one F (r L)
      simp only [b,δ,ite_eq_left rfl,hh,degreeMarkedParentCharge,hMissing,
        ite_false,zero_add,degreeBoundaryCharge,Option.some_ne_none] at *
      omega
    · have h1 := degree_marked_boundary_at_most_one F (p L)
      simp only [b,δ,ite_eq_left rfl,hh,degreeMarkedParentCharge,hMissing,
        ite_false,add_zero,degreeBoundaryCharge,Option.some_ne_none] at *
      omega
  have hf := long_marked_suffix_birth_deficit L F hF hProper b δ hδ hB hLast hDrop hDropLast
  have hsum : (∑ i∈F,b i)=(∑ i∈F,(degreeParentCharge F (p i)+degreeParentCharge F (r i))) := by
    apply sum_congr rfl
    intro i hi
    have hn : i≠L := Nat.ne_of_lt (mem_range.mp (hF hi))
    exact ite_eq_right hn
  rw [hsum] at hf
  simpa [b,δ] using hf

#print axioms degree_long_rooted_parent_charge
end
end JSP960.TerminalDegreeAdaptive
