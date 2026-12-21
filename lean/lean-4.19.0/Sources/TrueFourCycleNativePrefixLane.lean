module

public import TrueFourCycleNativePreplantedAttachment
public import TrueFourCycleNativeConeNamedRoster
@[expose] public section

/-! Actual eager read coverage of an open-core prefix. A gate is
traversed only after an invocation on the prefix; an eager candidate
does not advance the cone. Core-external branches keep a single
literal founding port. No assertion about the unvisited continuation
of the true recursion is required. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

inductive NamedPrefixReach (P : Presentation O C g os) (seed : Finset Edge)
    (roots : Set C) (xs : List (Action C O)) : C → Prop
  | root {c} : c∈roots → NamedPrefixReach P seed roots xs c
  | next {c o} : NamedPrefixReach P seed roots xs c →
      Action.invoke c o∈xs → faceEdges (P.kind o)⊆seed →
      NamedPrefixReach P seed roots xs (P.next o)

def oldTouchedConePort (P : Presentation O C g os) (seed : Finset Edge)
    (roots : Set C) (xs : List (Action C O)) (a : Edge) : Prop :=
  ∃ c, NamedPrefixReach P seed roots xs c ∧ a∈(P.data c).focus

theorem NamedPrefixReach.focus_core
    {P : Presentation O C g os} {seed : Finset Edge} {roots : Set C}
    {xs : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen xs) (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    {c : C} (hr : NamedPrefixReach P seed roots xs c) : (P.data c).focus⊆seed := by
  cases hr with
  | root hr => exact hRoots _ hr
  | next _ hi he =>
    intro e hm
    exact he ((Finset.mem_sdiff.mp ((P.childFocus _ _ (h.invoked_face_known P hi).1) ▸ hm)).1)

set_option maxHeartbeats 1800000 in
theorem actual_clean_prefix_eager_reads_stay_at_touched_ports
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    (∀ c o,Action.read c o∈xs → NamedPrefixReach P seed roots xs c ∨
      ∃ a, oldTouchedConePort P seed roots xs a ∧
        ∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a) ∧
    (∀ c o,Action.invoke c o∈xs → NamedPrefixReach P seed roots xs c ∨
      ∃ a, oldTouchedConePort P seed roots xs a ∧
        ∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a) := by
  classical
  intro hSeed L F
  have hA := clean_preplanted_entered_branches_have_one_actual_attachment
    P hHost h hc hCanon hAll hRoots offers hOffer hClean
  let Good (c : C) := NamedPrefixReach P seed roots xs c ∨
    ∃ a,oldTouchedConePort P seed roots xs a ∧
      ∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a
  change _ ∧ _
  apply hc.good_callers (G:=Good)
  · exact ⟨fun _ hr=>Or.inl (.root hr),by simp⟩
  · intro c o ho hg
    have hC := (h.invoked_face_known P ho).1
    obtain ⟨e,he,hE⟩ := (P.sound c o hC).2.2
    have heT := mem_faceEdges.mpr hE
    by_cases hN : faceEdges (P.kind o)⊆seed
    · rcases hg with hr|⟨_,_,hO⟩
      · exact Or.inl (.next hr ho hN)
      · exact ((hO e he).1 (hN heT)).elim
    · obtain ⟨a,ha,hFace,hChild⟩ := hA.2.1 c o ho hN
      refine Or.inr ⟨a,?_,hChild⟩
      rcases hg with hr|⟨b,hb,hO⟩
      · have heS := hr.focus_core h hRoots he
        have heF : e∈F.core := hA.1.symm ▸ heS
        have hEq : a=e := (hFace e heT).symm.trans (F.nearestCore_identity heF)
        exact hEq.symm ▸ ⟨c,hr,he⟩
      · have hEq := (hFace e heT).symm.trans (hO e he).2
        exact hEq.symm ▸ hb

theorem actual_named_prefix_directional_stage
    (P : Presentation O C g os) {L : ℕ}
    (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (ports : Fin L→Finset Edge)
    (hPorts : ∀ i,ports i={coneSpoke v vs (if dir then i.succ else i.castSucc),coneRim vs i})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen xs)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (hInit : ∀ c∈roots,∃ i,(P.data c).parent=some (τ i) ∧ (P.data c).focus⊆ports i)
    {c : C} (hr : NamedPrefixReach P seed roots xs c) :
    ∃ i j d, d∈roots ∧ (P.data d).parent=some (τ i) ∧
      (P.data c).parent=some (τ j) ∧ (P.data c).focus⊆ports j ∧
      (if dir then i.val ≤ j.val else j.val ≤ i.val) := by
  induction hr with
  | @root c hc =>
    obtain ⟨i,hi,hp⟩ := hInit c hc
    exact ⟨i,i,c,hc,hi,hi,hp,by cases dir <;> simp⟩
  | @next c o hr hi hN ih =>
    obtain ⟨i,j,d,hd,hdi,hcj,hp,hOrd⟩ := ih
    have ho := (hCh.invoked_face_known P hi).1
    obtain ⟨k,hk⟩ := hCore _ (P.sound c o ho).1 hN
    have hPar : (P.data (P.next o)).parent=some (τ k) :=
      (P.childParent c o ho).trans (congrArg some hk.symm)
    refine ⟨i,k,d,hd,hdi,hPar,?_⟩
    have hp' := hPorts j ▸ hp
    cases dir
    · have hStep := native_cone_next_gate_backward P v vs hv τ hτ ho j k hcj hk.symm hp'
      refine ⟨?_,?_⟩
      · rw [hStep.2,hPorts k]; exact Finset.Subset.rfl
      · change k.val ≤ i.val
        change j.val ≤ i.val at hOrd
        omega
    · have hStep := native_cone_next_gate_forward P v vs hv τ hτ ho j k hcj hk.symm hp'
      refine ⟨?_,?_⟩
      · rw [hStep.2,hPorts k]; exact Finset.Subset.rfl
      · change i.val ≤ k.val
        change i.val ≤ j.val at hOrd
        omega

end
end JSP960.TrueFourCycle

