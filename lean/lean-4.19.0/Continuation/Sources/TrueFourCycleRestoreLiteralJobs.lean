module

public import TrueFourCycleRestoreRimBanPrice
public import TrueFourCycleCappedMixedWitness
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.PhysicalInvocation
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.WitnessMass
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def restoreRoot {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (i : Fin J) : Call (Fin J) g os B :=
  rootCall i {edges i}

def restoreRimJobs {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (x : OfferType os × Fin 1 → ℝ) :
    List (MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) :=
  List.ofFn (fun i : Fin J=> ⟨fun o=>rawReplicaPriority os x (fun _=>0) o.2.val,
    restoreRoot edges B i,1⟩)

theorem restore_rim_job_count {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (x : OfferType os × Fin 1 → ℝ) :
    (restoreRimJobs edges B x).length=J := by simp [restoreRimJobs]

theorem restore_rim_job_root {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (x : OfferType os × Fin 1 → ℝ)
    (job : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ)
    (hJob : job∈restoreRimJobs edges B x) :
    ∃ i : Fin J, job.root=restoreRoot edges B i ∧
      job.get=(fun o=>rawReplicaPriority os x (fun _=>0) o.2.val) ∧ job.cutoff=(1:ℝ) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJob
  exact ⟨i,rfl,rfl,rfl⟩

theorem restore_rim_root_parent {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (i : Fin J) :
    (physicalCall (restoreRoot (os:=os) edges B i)).parent=none := rfl

theorem restore_rim_root_focus {g : Graph} {os : List Offer} {J : ℕ}
    (edges : Fin J ↪ HostEdge g) (B : ℕ) (i : Fin J) :
    (physicalCall (restoreRoot (os:=os) edges B i)).focus={(edges i).val} := by
  simp [restoreRoot,rootCall,physicalCall,physicalFocus]

theorem restore_rim_initial_extra_zero {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) {n : ℕ} (a b c d : Fin n) :
    extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d) []=∅ := by
  unfold extraSnapshot restoreRimSeed
  rw [advance_nil]
  exact sdiff_eq_empty_iff_subset.mpr subset_union_left

private def restoreCappedRimCertificate {n : ℕ} {g : Graph} {os : List Offer}
    (seed : Finset Edge) (seen : Finset ℕ) (B K J : ℕ) (fallback : Fin J)
    (x : OfferType os × Fin 1 → ℝ) (D η : ℝ) : Prop :=
  ∃ (u : Fin (2*23*(J*K)+1)) (j : Fin 2)
    (code : CappedMixedShape n seed.card u.val j.val (Nat.sub 1 j.val) 23 J)
    (S : DecodedCappedMixed u.val),
    decodeCappedMixed seed seen code=some S ∧
    S.support.card=seed.card+1+2*(u.val+1) ∧ S.support⊆g.toFinset ∧
    x∈cappedMixedEvent (g:=g) seed seen B K fallback (fun _ _ => (0 : Fin 1)) code ∧
    (PriorityClockLaw.clockMeasure clockMeasure
      (cappedMixedEvent (g:=g) (os:=os) seed seen B K fallback (fun _ _ => (0 : Fin 1)) code)).toReal ≤
      (1+2*D)^(4*23)*(((2*23*J:ℕ):ℝ)*((1+η)^2*timeBudget D))^u.val / (u.val.factorial : ℝ)

set_option maxHeartbeats 1300000 in
/-- Exact observed positive-excess certificate for all present rim cells, including the chord.
    One shared actual priority bank, no gate-clock resampling. The fixed cell's full induced
    seed (possibly 3,4,5 edges) is the certificate seed. -/
theorem restore_actual_rim_excess_decoded {n : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) (B K J : ℕ) (hJ : 0<J) (hK : K≤B)
    (edges : Fin J ↪ HostEdge g) (hEdge : ∀ i,(edges i).val∈restoreRimSeed g a b c d)
    (hLive : 3≤(restoreRimSeed g a b c d).card)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    {D η : ℝ} (hD : 0<D) (hη : 0≤η) :
    let os := restoreExterior (nativeRimInternal a b c d) (suffixCatalog all g)
    let hinit : ∀ T∈os,Eligible g T := fun T hT =>
      c4_suffix_catalog_eligible all g T ((restore_mem_exterior _ _ _).mp hT).1
    let P := actualPresentation (Fin J) g os B hinit
    let seed := restoreRimSeed g a b c d
    let seen := restoreRimVertices a b c d
    ∀ x : OfferType os × Fin 1 → ℝ,
      Function.Injective x →
      (¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x (fun _=>0)) K) →
      BannedPrivateUpper g os B K D η 48 →
      1≤(extraSnapshot P seed seen (mixedTrace P K (restoreRimJobs edges B x))).card →
      let J' : ℕ := (restoreRimJobs (os:=os) edges B x).length
      let i0 : Fin J' :=
        ⟨0, hJ.trans_eq (restore_rim_job_count (os := os) edges B x).symm⟩
      restoreCappedRimCertificate (n := n) (g := g) seed seen B K J' i0 x D η := by
  classical
  intro os hinit P seed seen x hx hRaw hPrice hCross J' i0
  let Js := restoreRimJobs (os:=os) edges B x
  let prio : Offer→ℝ := rawReplicaPriority os x (fun _=>0)
  let roots : Set (Call (Fin J) g os B) := Set.range (restoreRoot edges B)
  let fallback : Fin Js.length := i0
  have hRS (q : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) (hq : q∈Js) :
      q.root∈roots := by
    obtain ⟨i,hi,_,_⟩ := restore_rim_job_root edges B x q hq
    exact ⟨i,hi.symm⟩
  have hPar (q : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) (hq : q∈Js) :
      (physicalCall q.root).parent=none := by
    obtain ⟨i,hi,_,_⟩ := restore_rim_job_root edges B x q hq
    rw [hi,restore_rim_root_parent]
  have hDepth (q : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) (hq : q∈Js) :
      K+q.root.history.back.length≤B+1 := by
    obtain ⟨i,hi,_,_⟩ := restore_rim_job_root edges B x q hq
    rw [hi]
    change K+0≤B+1
    omega
  have hP (q : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) (hq : q∈Js) :
      q.get=(fun o=>prio o.2.val) := (restore_rim_job_root edges B x q hq).choose_spec.2.1
  have hInj : Function.Injective (fun o : OfferType os=>prio o.val) := by
    intro e f h
    have h' : x (e,(0:Fin 1))=x (f,(0:Fin 1)) := by simpa [prio] using h
    exact congrArg Prod.fst (hx h')
  have hEnabled (T : Offer) (hT : T∈os) : enabled seed T=true :=
    restore_exterior_enabled a b c d g T ((restore_mem_exterior _ _ _).mp hT).2
  have hSeeds (r : Call (Fin J) g os B) (hr : r∈roots) : (physicalCall r).focus⊆seed := by
    obtain ⟨i,rfl⟩ := hr
    rw [restore_rim_root_focus]
    exact Finset.singleton_subset_iff.mpr (hEdge i)
  have hc (q : MixedJob (Address (Fin J) g os B) (Call (Fin J) g os B) ℝ) (hq : q∈Js) :
      coversFocus seen (physicalCall q.root).focus := by
    intro e he
    have hm := hSeeds q.root (hRS q hq) he
    change e∈JSP960.BookJointSurvival.within seen g.toFinset at hm
    exact (Finset.mem_filter.mp hm).2
  have hSeedCount : 3≤seed.card := hLive
  have hInitial : seen.card≤2*seed.card := by
    have hs : seen.card≤4 := restore_rim_labels_card a b c d
    omega
  have hw := actual_mixed_capped_decoded_witness hinit K Js fallback roots hRS hPar hDepth
    (fun _=>prio) hP (fun _ _=>hInj) seed seen hEnabled hSeeds hCanon hBound
    (Finset.Subset.rfl) (by omega : 0<seed.card) hc os.toFinset (fun _ h=>List.mem_toFinset.mpr h) (fun _ _=>hRaw)
    x (fun _ _=>0) (fun _=>rfl) 4 (restore_rim_seed_sparse_four a b c d g) hInitial 1 hD hη hPrice
  have hStart : (extraSnapshot P seed seen []).card<1 := by
    rw [restore_rim_initial_extra_zero]
    decide
  unfold restoreCappedRimCertificate
  exact hw hStart hCross

end
end JSP960.TrueFourCycle
