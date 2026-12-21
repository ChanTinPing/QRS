module

-- Unverified adjacent-OFF threshold-one specialization of the actual capped series.
public import TrueFourCycleHigherOffReplicaJobs
public import TrueFourCycleHigherOffNativeCellRoster
public import TrueFourCycleAdjacentOneExcessLiteral
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- Every fixed-cell bad outcome of the literal shared/replica jobs has
the exact decoded certificate required by the guarded series.
In particular the code uses the same world coordinate per actual job. -/
theorem adjacent_literal_cell_has_one_witness
    {Root : Type*} {g : Graph} {os : List Offer} {B n s : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (D : ℕ)
    (root : Fin s→Call Root g os B) (fallback : Fin (s+s))
    (x : OfferType os × Fin (s+1)→ℝ) (hX : Function.Injective x)
    (hCap : ∀ pick : Offer→Fin (s+1),
      ¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hSeed : seed=within seen g.toFinset) (hSeedPos : 0<seed.card)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hParent : ∀ i,(physicalCall (root i)).parent=none)
    (hDepth : ∀ i,D+(root i).history.back.length≤B+1)
    (hFocus : ∀ i,(physicalCall (root i)).focus⊆seed)
    (hCovers : ∀ i,coversFocus seen (physicalCall (root i)).focus)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card)
    {d eta : ℝ} (hd : 0<d) (hEta : 0≤eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*1))) :
    let P := actualPresentation Root g os B hinit
    let Js := higherOffPhysicalJobs root x
    let cap := (2*a+15)*1
    let α := ((2*cap*(s+s):ℕ):ℝ)*((1+eta)^2*timeBudget d)
    1≤(extraSnapshot P seed seen (mixedTrace P D Js)).card →
    ∃ (b : Fin (2*cap*((s+s)*D)+1)) (j : Fin 2)
      (code : CappedMixedShape n seed.card b.val j.val (1-j.val) cap (s+s))
      (S : DecodedCappedMixed b.val),
      decodeCappedMixed seed seen code=some S ∧
      S.support.card=seed.card+1+2*(b.val+1) ∧ S.support⊆g.toFinset ∧
      x∈cappedMixedEvent (g:=g) seed seen B D fallback
        (fun i _=>higherOffReplicaIndex s i) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure (cappedMixedEvent (g:=g) (os:=os)
        seed seen B D fallback (fun i _=>higherOffReplicaIndex s i) code)).toReal
        ≤ (1+2*d)^(4*cap)*α^b.val/(b.val.factorial:ℝ) := by
  intro P Js cap α hFull
  have len : Js.length=s+s := higher_off_physical_jobs_length root x
  let slot : Fin Js.length→Offer→Fin (s+1) :=
    fun i _ => higherOffReplicaIndex s (Fin.cast len i)
  obtain ⟨hPrio,hInj,hRawCap,hRaw⟩ :=
    higher_off_canonical_jobs_price_inputs root x os.toFinset D hX hCap
  have hMember (J) (hJ : J∈Js) : ∃ i,J.root=root i := by
    change J∈List.ofFn (higherOffPhysicalJob root x) at hJ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨higherOffRootIndex s i,rfl⟩
  have hRootSet (J) (hJ : J∈Js) : J.root∈Set.range root := by
    obtain ⟨i,hi⟩ := hMember J hJ
    exact ⟨i,hi.symm⟩
  have hRoot (J) (hJ : J∈Js) : (physicalCall J.root).parent=none := by
    obtain ⟨i,hi⟩ := hMember J hJ
    rw [hi]
    exact hParent i
  have hDept (J) (hJ : J∈Js) : D+J.root.history.back.length≤B+1 := by
    obtain ⟨i,hi⟩ := hMember J hJ
    rw [hi]
    exact hDepth i
  have hCover (J) (hJ : J∈Js) : coversFocus seen (physicalCall J.root).focus := by
    obtain ⟨i,hi⟩ := hMember J hJ
    rw [hi]
    exact hCovers i
  have hRootSeed : ∀ c∈Set.range root,(physicalCall c).focus⊆seed := by
    rintro c ⟨i,rfl⟩
    exact hFocus i
  have h := adjacent_actual_single_excess_decoded hinit D Js (Fin.cast len.symm fallback)
    (Set.range root) hRootSet hRoot hDept canonicalJobPriority hPrio hInj seed seen hEnabled
    hRootSeed hCanon hBound (by rw [hSeed]) hSeedPos hCover os.toFinset
    (fun T hT => List.mem_toFinset.mpr hT) hRawCap x slot hRaw a hSparse hInitial hSeed hd hEta hLocal hFull
  -- Eliminate only the fibre-size cast, not any physical replica equalities.
  generalize hJlen : Js.length = jLen at len slot h
  clear hJlen
  subst jLen
  simpa [slot,α,cap] using h

#print axioms adjacent_literal_cell_has_one_witness
end
end JSP960.TrueFourCycle
