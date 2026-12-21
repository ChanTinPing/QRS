module

public import TrueFourCycleNativeLateNamedPivotPhysical
public import TrueFourCycleCanonicalBraceInputs
public import TrueFourCycleNativeLateGenuineCanonicalSix
@[expose] public section

/-! The literal six-selector raw tape of a declared named pivot
enters the one-extra cap code. The marked scalar is dropped
only after the named index has been fixed, so this attachment
does not multiply by the size of the exterior pivot space. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m n : ℕ}

set_option maxHeartbeats 8000000 in
theorem actual_raw_six_named_cap_has_decoded_witness
    (hinit : ∀ T∈os,Eligible g T)
    (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (x : RealKeys os Bool→ℝ) (hX : Function.Injective x)
    (D : ℕ) (hD : D≤B)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hKinds : ∀ T∈os,enabled seed T=true∨faceEdges T⊆seed)
    (hRoot : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed) (hPos : 0<seed.card)
    (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card) (hInitial : seen.card≤2*seed.card)
    {κ eta : ℝ} (hκ : 0<κ) (hEta : 0≤eta)
    (hLocal : BannedPrivateUpper g os B D κ eta (2+2*(2*a+15)))
    (hRaw : ∀ p : Offer→Fin 2,
      ¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os (nativeFin2Tape x) p) D) :
    let P := actualPresentation Root g os B hinit
    let Js := sixGroupedPhysicalStages phys T r t
    let cfg := Js.map (fun J=>purePhysicalStageJob J x)
    let cap := (2*a+15)*1
    let α := ((2*cap*6:ℕ):ℝ)*((1+eta)^2*timeBudget κ)
    1≤(extraSnapshot P seed seen (mixedTrace P D cfg)).card →
    ∃ (b : Fin (2*cap*(6*D)+1)) (j : Fin 2)
      (code : CappedMixedShape n seed.card b.val j.val (1-j.val) cap 6)
      (S : DecodedCappedMixed b.val),
      decodeCappedMixed seed seen code=some S ∧
      S.support.card=seed.card+1+2*(b.val+1) ∧ S.support⊆g.toFinset ∧
      nativeFin2Tape x∈cappedMixedEvent (g:=g) seed seen B D (0:Fin 6) (sixBracePick phys.symm (phys T)) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (cappedMixedEvent (g:=g) (os:=os) seed seen B D (0:Fin 6) (sixBracePick phys.symm (phys T)) code)).toReal≤
      (1+2*κ)^(4*cap)*α^b.val/(b.val.factorial:ℝ) := by
  classical
  intro P Js cfg cap α hFull
  let jobs := actualSixCanonicalJobs hinit phys.symm (phys T) (nativeFin2Tape x)
    (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
  have hLen : jobs.length=6 := rfl
  have hEq : cfg=jobs := by
    let ban : Finset Offer := ∅
    have hF : cfg=Js.map (fromScopedStage seed ban (x∘scopedReplayClockPhysical ban)) := by
      apply List.map_congr_left
      intro I _
      exact (raw_scoped_job_is_pure_physical seed ban x I).symm
    rw [hF,trueRawSixJobs_eq_scoped_physical_pullback seed ban phys T r t x]
    exact true_raw_six_jobs_are_canonical hinit phys T r t x
  rw [hEq] at hFull
  let roots := Set.range r
  have hRT (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈jobs) : J.root∈roots := by
    change J∈actualSixCanonicalJobs hinit phys.symm (phys T) (nativeFin2Tape x)
      (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) at hJ
    rw [←true_raw_six_jobs_are_canonical hinit phys T r t x] at hJ
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨sixSelectorRoot j,rfl⟩
  have hM (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈jobs) :
      ∃ j : Fin 3,J.root=r j := by
    obtain ⟨j,hj⟩ := hRT J hJ
    exact ⟨j,hj.symm⟩
  obtain ⟨hPrio,hInj,hLow,hReplica⟩ := canonical_six_recipe_all_inputs hinit phys.symm (phys T)
    (nativeFin2Tape x) (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
    (nativeFin2Tape_injective x hX) os.toFinset D hRaw
  let fallback : Fin jobs.length := ⟨0,by rw [hLen]; decide⟩
  let rep (j : Fin jobs.length) := sixBracePick phys.symm (phys T) (Fin.cast hLen j)
  have hParent (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈jobs) :
      (physicalCall J.root).parent=none := by
    obtain ⟨i,hi⟩ := hM J hJ
    rw [hi]
    simp [physicalCall,(hStart i).2]
  have hDepth (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈jobs) :
      D+J.root.history.back.length≤B+1 := by
    obtain ⟨i,hi⟩ := hM J hJ
    rw [hi,(hStart i).1,List.length_nil,Nat.add_zero]
    omega
  have hSeen (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈jobs) :
      coversFocus seen (physicalCall J.root).focus := by
    obtain ⟨i,hi⟩ := hM J hJ
    rw [hi]
    intro e he
    have hE : e∈within seen g.toFinset := hAll.symm ▸ hRoot i he
    exact (Finset.mem_filter.mp hE).2
  have hZero : (extraSnapshot P seed seen []).card<1 := by
    simp [extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hLocal' :
      BannedPrivateUpper g os B D κ eta (2+2*((2*a+15)*1)) := by simpa only [mul_one] using hLocal
  have hM := true_preplanted_mixed_cap_witness_for_named_pivot hinit D jobs fallback roots hRT hParent hDepth
    canonicalJobPriority hPrio hInj seed seen hKinds
    (by rintro c ⟨j,rfl⟩; exact hRoot j) hCanon hN (hAll.symm ▸ Finset.Subset.rfl) hPos hSeen
    os.toFinset (fun _=>List.mem_toFinset.mpr) hLow (nativeFin2Tape x) rep hReplica
    a hSparse hInitial 1 hκ hEta hLocal' hZero hFull
  exact hM

end
end JSP960.TrueFourCycle

