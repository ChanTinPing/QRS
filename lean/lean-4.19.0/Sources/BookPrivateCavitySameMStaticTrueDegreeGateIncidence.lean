module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialAtZero
public import BookPrivateCavitySameMStaticTrueDegreeGateInteriorPerturbed
public import BookPrivateCavitySameMStaticTrueDegreeGateStabilityPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T]

abbrev Catalog.GateMark (C : Catalog (E := E) (T := T)) :=
  {i : E×T // i.2∈C.offers i.1}

def Catalog.degreeGateIncidence (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q)) :
    PrivateIncidence E C.GateMark C.GateMark where
  faces e := (C.offers e).attach.image fun q=>⟨(e,q.1),q.2⟩
  left i := C.left i.1.1 i.1.2
  right i := C.right i.1.1 i.1.2
  selfMark := id
  leftMark i := ⟨(C.left i.1.1 i.1.2,i.1.2),(H _ _ i.2).1⟩
  rightMark i := ⟨(C.right i.1.1 i.1.2,i.1.2),(H _ _ i.2).2⟩
  markLeft i := C.left i.1.1 i.1.2
  markRight i := C.right i.1.1 i.1.2
  markLeftChild i := ⟨(C.left i.1.1 i.1.2,i.1.2),(H _ _ i.2).1⟩
  markRightChild i := ⟨(C.right i.1.1 i.1.2,i.1.2),(H _ _ i.2).2⟩

theorem degree_gate_incidence_face_card (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (e : E) :
    ((C.degreeGateIncidence H).faces e).card=(C.offers e).card := by
  unfold Catalog.degreeGateIncidence
  dsimp only
  rw [Finset.card_image_of_injective _ (fun _ _ h=>Subtype.ext (congrArg (fun b : C.GateMark=>b.1.2) h)),
    Finset.card_attach]

theorem degree_gate_incidence_sum (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (e : E) (f : C.GateMark→ℝ) :
    ∑ i∈(C.degreeGateIncidence H).faces e,f i=
      ∑ q∈(C.offers e).attach,f ⟨(e,q.1),q.2⟩ := by
  unfold Catalog.degreeGateIncidence
  dsimp only
  rw [Finset.sum_image (fun a _ b _ h=>Subtype.ext (congrArg (fun i : C.GateMark=>i.1.2) h))]

theorem degree_gate_incidence_face_row (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (e : E) (i : C.GateMark) (hi : i∈(C.degreeGateIncidence H).faces e) : i.1.1=e := by
  unfold Catalog.degreeGateIncidence at hi
  obtain ⟨q,_,hEq⟩ := Finset.mem_image.mp hi
  exact (congrArg (fun j : C.GateMark=>j.1.1) hEq).symm

end
end JSP960.BookPrivateCavity
