module

public import TrueFourCycleForwardNativeWordEvent
public import TrueFourCycleActualEnrollmentInclusion
@[expose] public section

/-! Recover the actual forward chronology and its natural seed
directly from the fixed named decoded word. Neither the acceptance
order nor the subset of forward probes is recolored after decoding. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

namespace NativeForwardWord
variable {d : ℕ} {os : List Offer} {label : Fin d ≃ OfferType os} {i : Fin d}
variable {w : List (ForwardArm×Offer)} {g : Graph}

def actualNames (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ) (r : OfferType os×Bool→ℝ) :
    List (ForwardPaidJob (Address Unit g os B) (Call Unit g os B)) :=
  List.ofFn (mixedForwardNamedJob W.key (W.caller B hinit)
    (fun j => twoRawForwardGetter (label i).val r (W.world B hinit k r j)))

theorem actual_forward_seed_is_inside (hinit : ∀ T∈os,Eligible g T) :
    faceEdges (label i).val⊆within (faceVerts (label i).val) g.toFinset := by
  intro e he
  have hT := hinit _ (List.mem_toFinset.mp (label i).property)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((eligible_iff_edges.mp hT) e (mem_faceEdges.mp he)),
    face_edge_endpoints he⟩

theorem actual_names_ready (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ) (r : OfferType os×Bool→ℝ) :
    ForwardJobsReady (actualPresentation Unit g os B hinit) (faceVerts (label i).val)
      (W.actualNames B hinit k r) := by
  let P := actualPresentation Unit g os B hinit
  let J := mixedForwardNamedJob W.key (W.caller B hinit)
    (fun j => twoRawForwardGetter (label i).val r (W.world B hinit k r j))
  let jobs := W.actualNames B hinit k r
  let cast : Fin jobs.length ≃ Fin w.length := finCongr List.length_ofFn
  have hJ (j : Fin jobs.length) : jobs.get j=J (cast j) := List.get_ofFn J j
  have hB := actual_forward_seed_is_inside (label:=label) (i:=i) hinit
  apply forward_jobs_ready_from_earlier_face_support P (faceVerts (label i).val)
    (faceEdges (label i).val) (fun _ he => (Finset.mem_filter.mp (hB he)).2) jobs
  · intro j
    rw [hJ]
    exact forwardDecodedCaller_eligible B hinit _ W.inPool W.noRepeated (cast j)
  · intro j e he
    rw [hJ] at he
    have h := forwardDecodedCaller_earlier B hinit _ W.inPool W.noRepeated (cast j) e he
    rcases h with h|⟨u,hu,he'⟩
    · exact Or.inl h
    · refine Or.inr ⟨cast.symm u,hu,?_⟩
      rw [hJ,Equiv.apply_symm_apply]
      exact he'

theorem actual_paid_word_has_mark (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ) (r : OfferType os×Bool→ℝ)
    (j : Fin w.length) :
    let P := actualPresentation Unit g os B hinit
    let J := mixedForwardNamedJob W.key (W.caller B hinit)
      (fun j => twoRawForwardGetter (label i).val r (W.world B hinit k r j))
    Action.invoke (J j).caller (J j).offer∈forwardPaidCompilation P k (W.actualNames B hinit k r) := by
  intro P J
  exact List.mem_flatMap.mpr ⟨J j,List.mem_ofFn.mpr ⟨j,rfl⟩,
    List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem actual_paid_enrolled_contains_named_faces (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ) (r : OfferType os×Bool→ℝ)
    (T : Offer) (hT : T∈w.map Prod.snd) :
    let P := actualPresentation Unit g os B hinit
    faceVerts T⊆advance P (faceVerts (label i).val)
      (forwardPaidCompilation P k (W.actualNames B hinit k r)) := by
  intro P
  obtain ⟨a,ha,hEQ⟩ := List.mem_map.mp hT
  obtain ⟨j,hj,hJ⟩ := List.mem_iff_getElem.mp ha
  have hChron := forward_paid_compilation_chronology P k (faceVerts (label i).val)
    (W.actualNames B hinit k r) (W.actual_names_ready B hinit k r)
  have hm := W.actual_paid_word_has_mark B hinit k r ⟨j,hj⟩
  have hKnown := (hChron.invoked_face_known P hm).2
  change faceVerts ((W.key ⟨j,hj⟩).val)⊆_ at hKnown
  have hTv : (W.key ⟨j,hj⟩).val=T := (congrArg Prod.snd hJ).trans hEQ
  rwa [hTv] at hKnown

end NativeForwardWord
end
end JSP960.TrueFourCycle
