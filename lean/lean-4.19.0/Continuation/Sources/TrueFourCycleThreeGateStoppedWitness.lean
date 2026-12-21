module

public import TrueFourCycleNativeLateNamedPivotCap
public import TrueFourCycleThreePhysicalGateJobs
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- One replica, actual same-clock mixed jobs. The live extra at the
first crossing is priced with all four original seed labels. -/
theorem three_gate_stopped_capped_code
    {g : Graph} {os : List Offer} {B D n : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hDB : D≤B+1)
    (e f d : HostEdge g) (s : ℝ)
    (x : OfferType os × Fin 1 → ℝ) (hx : Function.Injective x)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hEnable : ∀ T∈os,enabled seed T=true)
    (hRoots : ∀ z∈[e,f,d], z.val∈seed)
    (hCover : ∀ z∈[e,f,d], coversFocus seen ({z.val} : Finset Edge))
    (hCanon : ∀ z∈g.toFinset,z.1<z.2) (hBound : ∀ z∈g.toFinset,z.2<n)
    (hStart : within seen g.toFinset=seed)
    (hSeedPos : 0<seed.card) (hS : ∀ U, (within U seed).card≤2*U.card)
    (hInitial : seen.card≤2*seed.card)
    (hWalk : ¬ rawOfferWalkWithin os.toFinset (rawReplicaPriority os x (fun _=>0)) D)
    {H eta : ℝ} (hH : 0<H) (hEta : 0≤eta)
    (hPrice : BannedPrivateUpper g os B D H eta 40) :
    let τ := fun o : OfferType os => x (o,0)
    let Js := threePhysicalGateJobs (L:=B) τ e f d s
    let P := actualPresentation (Fin 3) g os B hinit
    let α := (114:ℝ)*((1+eta)^2*timeBudget H)
    1 ≤ (extraSnapshot P seed seen (mixedTrace P D Js)).card →
    ∃ (b : Fin (38*(3*D)+1)) (j : Fin 2)
      (code : CappedMixedShape n seed.card b.val j.val (1-j.val) 19 3)
      (S : DecodedCappedMixed b.val),
      decodeCappedMixed seed seen code=some S ∧
      S.support.card=seed.card+1+2*(b.val+1) ∧ S.support⊆g.toFinset ∧
      x ∈ cappedMixedEvent (W:=1) (g:=g) seed seen B D 0 (fun _ _=>0) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (cappedMixedEvent (W:=1) (g:=g) (os:=os) seed seen B D 0 (fun _ _=>0) code)).toReal ≤
        (1+2*H)^76*α^b.val/(b.val.factorial:ℝ) := by
  classical
  intro τ Js P α hCross
  let p := rawReplicaPriority os x (fun _=>0)
  let roots : Set (Call (Fin 3) g os B) := {r | ∃ J∈Js, J.root=r}
  have hRS : ∀ J∈Js, J.root∈roots := fun J hJ=>⟨J,hJ,rfl⟩
  have hPrio : ∀ J∈Js, J.get=fun o=>p o.2.val := by
    intro J hJ
    have he (o : OfferType os) : p o.val=τ o := by
      simp [p,τ,rawReplicaPriority,List.mem_toFinset.mp o.property]
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;> exact funext (fun o=>(he o.2).symm)
  have hInj : Function.Injective (fun o : OfferType os=>p o.val) := by
    intro u v h
    have he (o : OfferType os) : p o.val=x (o,0) := by
      simp [p,rawReplicaPriority,List.mem_toFinset.mp o.property]
    change p u.val=p v.val at h
    rw [he u,he v] at h
    exact congrArg Prod.fst (hx h)
  have hRoot : ∀ J∈Js,(physicalCall J.root).parent=none := by
    intro J hJ
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;> rfl
  have hDepth : ∀ J∈Js,D+J.root.history.back.length≤B+1 := by
    intro J hJ
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;> simpa [rootCall,History.empty] using hDB
  have hRootSeed : ∀ c∈roots,(physicalCall c).focus⊆seed := by
    rintro c ⟨J,hJ,rfl⟩
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;>
      simp [physicalCall,physicalFocus,rootCall,hRoots e (by simp),hRoots f (by simp),hRoots d (by simp)]
  have hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus := by
    intro J hJ
    simp only [Js,threePhysicalGateJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl <;>
      simpa [physicalCall,physicalFocus,rootCall] using hCover _ (by simp)
  have hZero : (extraSnapshot P seed seen []).card<1 := by
    simp [extraSnapshot,hStart,timelineVisits,firstIntroductions,listedBirthEdges]
  have Hc := true_preplanted_mixed_cap_witness_for_named_pivot
    hinit D Js ⟨0,show 0<3 by decide⟩ roots hRS hRoot hDepth (fun _=>p) hPrio (fun _ _=>hInj)
    seed seen (fun T hT=>Or.inl (hEnable T hT)) hRootSeed
    hCanon hBound (by rw [hStart]) hSeedPos hSeen os.toFinset (fun _=>List.mem_toFinset.mpr)
    (fun _ _=>hWalk) x (fun _ _=>0) (fun _=>rfl)
    2 hS hInitial 1 hH hEta hPrice
  exact Hc hZero hCross

#print axioms three_gate_stopped_capped_code
end
end JSP960.TrueFourCycle
