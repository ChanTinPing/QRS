module

public import ERResidualCode
public import ERReportRestoredVisible
@[expose] public section

/-! Bookkeeping of free addresses under a labelled star insertion. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction


variable {S : Type} [Fintype S]

def holeSum (G : Graph S) (f : S → ℝ) :=
  ∑ x, if ∀ y, ¬ G x y then f x else 0

variable (R : Finset S) (r : S) (hr : r ∈ R)
  (G : Graph (OldSlots R)) (v : SiblingSlots R r → OldSlots R)

theorem hole_split (f : S → ℝ) :
    holeSum (encodedActualGraph R r hr (G,v)) f =
      (∑ x : OldSlots R, if (∀ y, ¬ G x y) ∧ (∀ j, v j ≠ x) then f x.val else 0) + f r := by
  let c := splitPhysical R r hr
  let D := encodedActualGraph R r hr (G,v)
  have old (x : OldSlots R) :
      (∀ z, ¬ D (c (.inl (.inl x))) z) ↔ (∀ y, ¬ G x y) ∧ (∀ j, v j ≠ x) := by
    rw [← c.forall_congr_right]
    simp [D,c,encodedActualGraph,graphWithNominatedHole,Graph.grow,Sum.forall]
  have sib (j : SiblingSlots R r) : ¬ (∀ z, ¬ D (c (.inl (.inr j))) z) := by
    intro h
    apply h (c (.inl (.inl (v j))))
    simp [D,c,encodedActualGraph,graphWithNominatedHole,Graph.grow]
  have free : ∀ z, ¬ D (c (.inr ())) z := by
    intro z
    simp [D,c,encodedActualGraph,graphWithNominatedHole]
  change holeSum D f = _
  unfold holeSum
  rw [← c.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · simp only [old,sib,ite_false,sum_const_zero,add_zero]
    rfl
  · rw [Fintype.sum_unique,ite_eq_left free]
    rfl


theorem hole_remove (hv : Function.Injective v) (hh : ∀ j y, ¬ G (v j) y) (f : S → ℝ) :
    holeSum (encodedActualGraph R r hr (G,v)) f + ∑ j, f (v j).val =
      holeSum G (fun x => f x.val) + f r := by
  rw [hole_split,add_right_comm]
  congr 1
  let L := univ.image v
  let q (x : OldSlots R) := if ∀ y, ¬ G x y then f x.val else 0
  have eq : (∑ j, f (v j).val) = ∑ x ∈ L, q x := by
    rw [show L = univ.image v from rfl,sum_image hv.injOn]
    exact sum_congr rfl fun j _ => (ite_eq_left (hh j)).symm
  rw [eq,add_comm]
  refine Eq.trans ?_ (sum_add_sum_compl L q)
  congr 1
  rw [← show univ.filter (fun x => x ∉ L) = Lᶜ by ext; simp, sum_filter]
  apply sum_congr rfl
  intro x _
  have he : x ∉ L ↔ ∀ j, v j ≠ x := by simp [L]
  simp only [he,q]
  split_ifs <;> tauto

theorem hole_sum_one (D : Graph S) :
    holeSum D (fun _ => 1) = (Fintype.card {x : S // ∀ y, ¬ D x y} : ℝ) := by
  rw [holeSum,← sum_filter,Fintype.card_subtype]
  simp

theorem hole_card (hv : Function.Injective v) (hh : ∀ j y, ¬ G (v j) y) :
    Fintype.card {x : S // ∀ y, ¬ encodedActualGraph R r hr (G,v) x y} +
      Fintype.card (SiblingSlots R r) =
      Fintype.card {x : OldSlots R // ∀ y, ¬ G x y} + 1 := by
  have h := hole_remove R r hr G v hv hh (fun _ => 1)
  simp only [hole_sum_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

#print axioms hole_card
end Response.ERLower.Macro
