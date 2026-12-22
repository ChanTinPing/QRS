module

public import BookPrivateCavitySameMStaticActualMaskHalf
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*}

def multiRootGraph (A : V→V→Bool) (row : I→Bool→V→Bool) :
    Sum (I×Bool) V→Sum (I×Bool) V→Bool
  | .inl _,.inl _ => false
  | .inl r,.inr x => row r.1 r.2 x
  | .inr x,.inl r => row r.1 r.2 x
  | .inr x,.inr y => A x y

def allMultiRowsTriangleOkay (A : V→V→Bool) (row : I→Bool→V→Bool) : Prop :=
  ∀ i b x y,row i b x=true → row i b y=true → A x y=true → False

/-- With all exposed roots mutually nonadjacent, the only new triangle constraints
are within individual rows. No joint condition on different pairs of roots remains. -/
theorem multiRoot_triangle_exact (A : V→V→Bool) (row : I→Bool→V→Bool) :
    triangleFreeBool (multiRootGraph A row) ↔
      triangleFreeBool A ∧ allMultiRowsTriangleOkay A row := by
  constructor
  · intro h
    refine ⟨fun x y z=>h (Sum.inr x) (Sum.inr y) (Sum.inr z),?_⟩
    intro i b x y
    exact h (Sum.inl (i,b)) (Sum.inr x) (Sum.inr y)
  · rintro ⟨hE,hR⟩ a b c hab hac hbc
    cases a <;> cases b <;> cases c <;> simp only [multiRootGraph,Bool.false_eq_true] at hab hac hbc
    · exact hR _ _ _ _ hab hac hbc
    · exact hR _ _ _ _ hab hbc hac
    · exact hR _ _ _ _ hac hbc hab
    · exact hE _ _ _ hab hac hbc

variable [Fintype I] [Fintype V]

def rowMass (row : I→Bool→V→Bool) (i : I) (a : Bool) : ℕ :=
  ∑ x, if row i a x then 1 else 0

def extIncident (row : I→Bool→V→Bool) (i : I) (x : V) : ℕ :=
  (if row i false x then 1 else 0)+(if row i true x then 1 else 0)

def graphVertexDeg {W : Type*} [Fintype W] (adj : W→W→Bool) (x : W) : ℕ :=
  ∑ y,if adj x y then 1 else 0

omit [Fintype I] in
theorem multiRoot_degree_root [Fintype I] (A : V→V→Bool)
    (row : I→Bool→V→Bool) (i : I) (a : Bool) :
    graphVertexDeg (multiRootGraph A row) (Sum.inl (i,a))=rowMass row i a := by
  unfold graphVertexDeg rowMass
  rw [Fintype.sum_sum_type]
  simp [multiRootGraph]
  exact Finset.sum_boole (fun x : V => row i a x = true) Finset.univ

theorem multiRoot_degree_exterior (A : V→V→Bool) (row : I→Bool→V→Bool) (x : V) :
    graphVertexDeg (multiRootGraph A row) (Sum.inr x)=
      graphVertexDeg A x+∑ i,extIncident row i x := by
  unfold graphVertexDeg extIncident
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [multiRootGraph]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.univ_bool,Finset.sum_insert,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton]
  exact Nat.add_comm _ _

theorem multiRoot_exterior_degrees_unchanged (A : V→V→Bool) (row row' : I→Bool→V→Bool)
    (hS : ∀ i x,extIncident row i x=extIncident row' i x) :
    ∀ x,graphVertexDeg (multiRootGraph A row) (Sum.inr x)=
      graphVertexDeg (multiRootGraph A row') (Sum.inr x) := by
  intro x
  rw [multiRoot_degree_exterior,multiRoot_degree_exterior]
  simp only [hS]

theorem multiRoot_spoke_mass_exact (row : I→Bool→V→Bool) :
    (∑ i,(rowMass row i false+rowMass row i true))=∑ i,∑ x,extIncident row i x := by
  unfold rowMass extIncident
  simp only [Finset.sum_add_distrib]

end JSP960.BookPrivateCavity.SameM
