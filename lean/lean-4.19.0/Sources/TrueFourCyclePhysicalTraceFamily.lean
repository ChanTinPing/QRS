module

public import TrueFourCycleSuccessfulTraceFamily
public import BookJointSurvivalTrimReset
@[expose] public section

/-! The support of a successful paired replay may be assigned to two
actual earlier sources. The only physical restriction is that each
eligible triangle touches at most one resource in each individual
focus. Resetting root identities leaves the child bodies unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem same_FocusCall (c d : FocusCall) (hF : c.focus=d.focus) (hP : c.parent=d.parent) : c=d := by
  cases c
  cases d
  cases hF
  cases hP
  rfl

def focusHasSingleContact (c : Call Root g os L) : Prop :=
  ∀ e∈(physicalCall c).focus,∀ f∈(physicalCall c).focus,∀ T : Offer,
    (physicalCall c).parent≠some T → e∈faceEdges T → f∈faceEdges T → e=f

theorem just_one_focus_has_single_contact (c : Call Root g os L)
    (e : Edge) (h : (physicalCall c).focus={e}) : focusHasSingleContact c := by
  intro u hu v hv _ _ _ _
  rw [h] at hu hv
  exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm

theorem parent_inside_focus_has_single_contact (c : Call Root g os L)
    (T : Offer) (hP : (physicalCall c).parent=some T) (hF : (physicalCall c).focus⊆faceEdges T) :
    focusHasSingleContact c := by
  intro e he f hf U hU heU hfU
  by_contra hne
  exact hU (hP.trans (congrArg some (offer_eq_of_two_edges hne (hF he) (hF hf) heU hfU)))

theorem canonical_projection_catalog_mem (c : Call Root g os L) (T : OfferType os) :
    T∈(catalog c).map Prod.snd ↔ candidate (physicalCall c).focus (physicalCall c).parent T.val := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (catalog_mem.mp ha).2
  · intro h
    exact List.mem_map.mpr ⟨(c,T),catalog_mem.mpr ⟨rfl,h⟩,rfl⟩

theorem canonical_projection_catalog_nodup (c : Call Root g os L) :
    ((catalog c).map Prod.snd).Nodup := by
  apply List.Nodup.map_on _ (canonical_catalog_nodup_here c)
  intro a ha b hb he
  exact Prod.ext ((catalog_mem.mp ha).1.trans (catalog_mem.mp hb).1.symm) he

theorem canonical_body_depends_only_on_physical
    (hinit : ∀ T∈os,Eligible g T) (p : OfferType os→ℝ) (hp : Function.Injective p)
    (fuel : ℕ) (c d : Call Root g os L) (hM : physicalCall c=physicalCall d) (t : ℝ) :
    let stamp := fun (_ : Call Root g os L) (o : Address Root g os L) => o.2.val
    let A := timed (p ∘ Prod.snd) catalog nextCall fuel c t
    let B := timed (p ∘ Prod.snd) catalog nextCall fuel d t
    invocationCode stamp A.1=invocationCode stamp B.1 ∧ A.2=B.2 := by
  intro stamp A B
  let X := actualPresentation Root g os L hinit
  have hCat (c d : Call Root g os L) (h : physicalCall c=physicalCall d) :
      ((catalog c).map Prod.snd).Perm ((catalog d).map Prod.snd) := by
    apply (List.perm_ext_iff_of_nodup (canonical_projection_catalog_nodup c)
      (canonical_projection_catalog_nodup d)).mpr
    intro T
    rw [canonical_projection_catalog_mem,canonical_projection_catalog_mem,h]
  have hLocal (c d : Call Root g os L) (h : physicalCall c=physicalCall d)
      (a : Address Root g os L) (ha : a∈catalog c) (b : Address Root g os L)
      (hb : b∈catalog d) (he : a.2=b.2) :
      stamp c a=stamp d b ∧ physicalCall (nextCall a)=physicalCall (nextCall b) := by
    have hf : (physicalCall c).focus=(physicalCall d).focus :=
      congrArg FocusCall.focus h
    have hA := X.childFocus c a ha
    have hB := X.childFocus d b hb
    have hv : X.kind a=X.kind b := congrArg Subtype.val he
    refine ⟨hv,?_⟩
    apply same_FocusCall
    · change (X.data (X.next a)).focus=(X.data (X.next b)).focus
      rw [hA,hB,hv]
      exact congrArg (fun S => faceEdges (X.kind b)\S) hf
    · exact congrArg (fun T : OfferType os => some T.val) he
  exact timed_invocation_relabeled p hp Prod.snd Prod.snd catalog catalog nextCall nextCall
    (fun x y => physicalCall x=physicalCall y) stamp stamp hCat hLocal fuel c d hM t

set_option maxHeartbeats 1100000 in
theorem physical_successful_family_covers_replay
    {I : Type*} (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p) (fuel : ℕ)
    (c : Call Root g os L) (d : I→Call Root g os L) (t : ℝ)
    (hSmall : focusHasSingleContact c) (hLarge : ∀ j,focusHasSingleContact (d j))
    (hCover : ∀ e∈(physicalCall c).focus,∃ j,e∈(physicalCall (d j)).focus)
    (hParent : ∀ j (T : OfferType os),(physicalCall (d j)).parent=some T.val → t≤p T)
    (hPass : ∀ j,(timed (p ∘ Prod.snd) catalog nextCall fuel (d j) t).2=true) :
    let stamp := fun (_ : Call Root g os L) (o : Address Root g os L) => o.2.val
    let A := timed (p ∘ Prod.snd) catalog nextCall fuel c t
    let B := fun j => timed (p ∘ Prod.snd) catalog nextCall fuel (d j) t
    A.2=true ∧ ∀ T∈invocationCode stamp A.1,∃ j,T∈invocationCode stamp (B j).1 := by
  intro stamp A B
  cases fuel with
  | zero => exact ⟨rfl,by simp [A,invocationCode,timed,invocations]⟩
  | succ fuel =>
    apply timedBatch_labels_lifted_to_timed (p ∘ Prod.snd) catalog nextCall stamp
      fuel c d t hPass
    intro a ha hTclock
    let X := actualPresentation Root g os L hinit
    obtain ⟨hSlot,⟨hPar,e,he,heT⟩⟩ := catalog_mem.mp ha
    have he' : e∈faceEdges a.2.val := mem_faceEdges.mpr heT
    obtain ⟨j,hj⟩ := hCover e he
    have hjP : (physicalCall (d j)).parent≠some a.2.val :=
      fun hi => (not_lt_of_ge (hParent j a.2 hi)) hTclock
    let b : Address Root g os L := (d j,a.2)
    have hb : b∈catalog (d j) := catalog_mem.mpr ⟨rfl,hjP.symm,e,hj,heT⟩
    have hFC : faceEdges a.2.val \ (physicalCall c).focus=faceEdges a.2.val \ {e} := by
      ext f
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · rintro ⟨hF,hC⟩
        exact ⟨hF,fun eq => hC (eq.symm ▸ he)⟩
      · rintro ⟨hF,hNe⟩
        exact ⟨hF,fun hC => hNe (hSmall f hC e he a.2.val hPar.symm hF he')⟩
    have hFD : faceEdges a.2.val \ (physicalCall (d j)).focus=faceEdges a.2.val \ {e} := by
      ext f
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · rintro ⟨hF,hC⟩
        exact ⟨hF,fun eq => hC (eq.symm ▸ hj)⟩
      · rintro ⟨hF,hNe⟩
        exact ⟨hF,fun hC => hNe (hLarge j f hC e hj a.2.val hjP hF he')⟩
    have hSame : physicalCall (nextCall a)=physicalCall (nextCall b) := by
      apply same_FocusCall
      · change (X.data (X.next a)).focus=(X.data (X.next b)).focus
        rw [X.childFocus c a ha,X.childFocus (d j) b hb]
        exact hFC.trans hFD.symm
      · rfl
    have h := canonical_body_depends_only_on_physical hinit p hp fuel (nextCall a)
      (nextCall b) hSame (p a.2)
    exact ⟨j,b,hb,rfl,rfl,h.2,fun z hz => h.1 ▸ hz⟩

end
end JSP960.TrueFourCycle
