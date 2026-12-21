module

public import TrueFourCycleActualClipDirty
public import BookJointSurvivalZeroAssembly
public import BookJointSurvivalRepeatGeometry
public import BookJointSurvivalPricedNormal
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation MeasureTheory Set FirstRead
noncomputable section

/-- An all-internal-off roster really is enabled for the whole live rim
seed: two physical rim edges in a remaining face would force that face
entirely inside the four roots. This is why the singleton clean price
does not have to discard the other already-live rim edges. -/
theorem all_internal_off_enabled
    (os : List Offer) (seed : Finset Edge) (seen : Finset ℕ)
    (hSeed : ∀ e∈seed,e.1∈seen ∧ e.2∈seen)
    (hOff : ∀ T∈os,¬faceVerts T⊆seen) :
    ∀ T∈os,enabled seed T=true := by
  classical
  intro T hT
  unfold enabled
  apply decide_eq_true_eq.mpr
  by_contra! h
  obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp (show 1<(faceEdges T∩seed).card by omega)
  obtain ⟨heT,heS⟩ := Finset.mem_inter.mp he
  obtain ⟨hfT,hfS⟩ := Finset.mem_inter.mp hf
  have hE := hSeed e heS
  have hF := hSeed f hfS
  exact hOff T hT (two_focus_resources_enroll_face heT hfT hne hE.1 hE.2 hF.1 hF.2)

/-- Actual clean all-off singleton under raw physical clocks, with seen
vertices including the four roots and seed allowed to include all live
rims. The price is the already verified private root law, not an
independence assumption on actual triangle clocks. -/
theorem actual_all_off_clean_singleton_upper
    {Root : Type*} [Fintype Root] [DecidableEq Root] (r : Root)
    {g : Graph} {os : List Offer} {B : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (hDepth : k≤B+1)
    (e : HostEdge g) (seen : Finset ℕ) (seed : Finset Edge)
    (hCover : coversFocus seen ({e.val}:Finset Edge))
    (hCanon : ∀ a∈g.toFinset,a.1<a.2) (hSeed : seed⊆within seen g.toFinset)
    (hOff : ∀ T∈os,¬faceVerts T⊆seen)
    (d eta : ℝ) (hLocal : (callMass (rootCall (os:=os) (L:=B) r {e}) k 1).toReal≤
      (1+eta)*benchmark d 1) :
    let P := actualPresentation Root g os B hinit
    let c := rootCall (os:=os) (L:=B) r {e}
    let A : Set (OfferType os→ℝ) := {x |
      let tr := timedBook (x ∘ Prod.snd) catalog nextCall k 1 [c]
      tr.2=true ∧ extraSnapshot P seed seen tr.1=∅}
    (PriorityClockLaw.clockMeasure clockMeasure A).toReal≤(1+eta)*benchmark d 1 := by
  classical
  intro P c A
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let O := Address Root g os B
  let K := OfferType os
  let ι : K↪(O⊕K) := ⟨Sum.inr,Sum.inr_injective⟩
  have hEnabled := all_internal_off_enabled os seed seen (by
    intro u hu
    have hs := Finset.mem_filter.mp (hSeed hu)
    exact hs.2) hOff
  have hMeas : MeasurableSet A := by
    have hh := timedBook_fibers (fun (x : K→ℝ) (o : O)=>x o.2)
      (fun o=>measurable_pi_apply o.2) catalog nextCall k [c] 1
    exact hh.event (fun tr=>tr.2=true ∧ extraSnapshot P seed seen tr.1=∅)
  have hPre : (fun (x : Tape O K ℝ) o=>x (ι o)) ⁻¹' A =
      canonicalZeroEvent (L:=B) hinit [r] (fun _=>{e}) k 1 seed seen := by
    ext x
    let Y := timedBook (fun o : O=>x (.inr o.2)) catalog nextCall k 1 [c]
    let W := (Eager.book (fun o : O=>catalog (nextCall o)) k
      (rootInput (L:=B) (os:=os) [r] (fun _=>{e}) (1:ℝ))).run
        (fun o=>x (.inr o.2))
    have h := congrArg Prod.snd (timedBook_reads (fun o : O=>x (.inr o.2))
      catalog nextCall k 1 [c])
    change Y.2=W.2 at h
    change (Y.2=true ∧ extraSnapshot P seed seen Y.1=∅) ↔
      (W.2=true ∧ extraSnapshot P seed seen Y.1=∅)
    rw [h]
  have hMap := (clock_marginal_embedding clockMeasure ι).measure_preimage hMeas.nullMeasurableSet
  rw [hPre] at hMap
  have hBound := actual_zero_extra_mass_le_product clockMeasure hinit [r] (fun _=>{e}) k 1
    seed seen hCanon hSeed hEnabled (by simp) hDepth
    (by intro t ht; simpa [physicalFocus] using hCover)
    (by intro t ht u hu h; simp only [List.mem_singleton] at ht hu; exact (h (ht.trans hu.symm)).elim)
  rw [hMap] at hBound
  have hFin :
      (∏ t∈([r] : List Root).toFinset,
        (Measure.pi (fun _ : O=>clockMeasure)) (rootPass (rootCall t {e}) k 1))≠⊤ :=
    ENNReal.prod_ne_top (fun _ _=>measure_ne_top _ _)
  have hh := ENNReal.toReal_mono hFin hBound
  exact (by simpa [callMass,rootPass] using hh :
    (PriorityClockLaw.clockMeasure clockMeasure A).toReal≤(callMass c k 1).toReal).trans hLocal

#print axioms all_internal_off_enabled
#print axioms actual_all_off_clean_singleton_upper
end
end JSP960.TrueFourCycle
