module

public import CriticalQueryActualLateNativeReferenceAcyclicRoster
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
noncomputable section
@[irreducible] def nativeFullForestProb (k : ℕ) (q : ℝ) (h0 : 0≤q) (h1:q≤1) :=
  eventProb (bitField (E:=Finset (Fin k)) q h0 h1)
      (fun z=>(referenceRosterGraph (univ : Finset (Fin k)) z).IsAcyclic)

/-! The two expansions of the probability come with different syntactic
deciders on Fin; keep the one finite coordinate choice explicit. -/
private noncomputable def nativeForestProbDec (k : ℕ)
    (d : DecidableEq (Fin k))
    (q : ℝ) (h0 : 0≤q) (h1:q≤1) : ℝ :=
  letI := d
  eventProb (bitField (E:=↥((univ : Finset (Fin k)).powersetCard 2)) q h0 h1)
    (fun z=>(forestRosterBitGraph (univ : Finset (Fin k)) z).IsAcyclic)

set_option maxHeartbeats 2000000 in
theorem native_reference_acyclic_roster_as_full_fin {V : Type*} [LinearOrder V]
    (U : Finset V) (k : ℕ) (e : ↥U≃o↥(univ : Finset (Fin k))) (q : ℝ) (h0 : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=↥(U.powersetCard 2)) q h0 h1) (fun z=>(forestRosterBitGraph U z).IsAcyclic)=
    nativeFullForestProb k q h0 h1 := by
  unfold nativeFullForestProb
  have a := native_roster_acyclic_event_reindex U (univ : Finset (Fin k)) e q h0 h1
  have b := native_ref_full_bits_acyclic_vs_roster k q h0 h1
  let dA : DecidableEq (Fin k) := (@Fin.instLinearOrder k).toDecidableEq
  let dB : DecidableEq (Fin k) := instDecidableEqFin k
  change _=nativeForestProbDec k dA q h0 h1 at a
  change _=nativeForestProbDec k dB q h0 h1 at b
  exact a.trans ((congrArg (fun D=>nativeForestProbDec k D q h0 h1)
    (Subsingleton.elim dA dB)).trans b.symm)
#print axioms native_reference_acyclic_roster_as_full_fin
end
end JSP960.CriticalQuery.FixedSample

