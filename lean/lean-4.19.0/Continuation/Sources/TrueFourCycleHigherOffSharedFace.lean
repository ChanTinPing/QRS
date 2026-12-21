module

public import TrueFourCycleHigherOffInducedEnabled
public import TrueFourCycleFirstExtraOffers
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem higher_off_shared_eager_face_registered {m : ℕ}
    (L : BirthLog m) (U : Offer) {e f : Edge}
    (he : e ∈ faceEdges U) (hf : f ∈ faceEdges U) (hne : e ≠ f)
    (heL : e ∈ L.ordinary ∪ L.extra) (hfL : f ∈ L.ordinary ∪ L.extra)
    (hU : faceEdges U ⊆ L.host) :
    faceEdges U ⊆ L.ordinary ∪ L.extra := by
  have heR := heL
  have hfR := hfL
  rw [L.enrolled_partition] at heR hfR
  have he' := (Finset.mem_filter.mp heR).2
  have hf' := (Finset.mem_filter.mp hfR).2
  exact L.known_face_registered U hU
    (two_focus_resources_enroll_face he hf hne he'.1 he'.2 hf'.1 hf'.2)

theorem higher_off_shared_eager_nonbirth_has_unique_extra {m : ℕ}
    (L : BirthLog m) (U : Offer) {e f z : Edge}
    (he : e ∈ faceEdges U) (hf : f ∈ faceEdges U) (hne : e ≠ f)
    (heL : e ∈ L.ordinary ∪ L.extra) (hfL : f ∈ L.ordinary ∪ L.extra)
    (hU : faceEdges U ⊆ L.host) (hEn : enabled L.seed U = true)
    (hUnique : L.extra={z}) (hNoBirth : ¬L.asEnrollment.birthFace U) :
    z ∈ faceEdges U := by
  obtain ⟨q,hq,hqE⟩ := exceptional_has_extra
    (E:=L.asEnrollment)
    ⟨higher_off_shared_eager_face_registered L U he hf hne heL hfL hU,hEn⟩ hNoBirth
  change q∈L.extra at hqE
  rw [hUnique, Finset.mem_singleton] at hqE
  simpa [hqE] using hq

#print axioms higher_off_shared_eager_face_registered
#print axioms higher_off_shared_eager_nonbirth_has_unique_extra
end
end JSP960.TrueFourCycle
