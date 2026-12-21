module

public import TrueFourCycleOwnedBraceTransfer
@[expose] public section

/-! The geometric owner-injectivity condition is the actual
NoConflict predicate used by the signed first-read transfer. Real
finite type and resource coordinate labels are respected exactly. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C R : Type*} {g : Graph} {os : List Offer}

theorem actual_owned_readout_noConflict
    (P : Presentation O C g os) (offers : Finset Offer)
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (roots : Set C) (hC : Causal P.next (roots,∅) xs)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    {d : ℕ} (labels : Fin d ↪ Offer) (resources : R ↪ Edge)
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (q : List (O × Bool))
    (hLabels : ∀ o, labels (kind o) = P.kind o)
    (hRead : ∀ o ∈ q, ∃ c, Action.read c o.1 ∈ xs ∧
      resources (owner o.1) ∈ (P.data c).focus ∧ resources (owner o.1) ∈ faceEdges (P.kind o.1)) :
    let L := hCh.birthLog P hHost hCanon hSeed
    let K := (L.asResourceForest.retain (L.repairMarks offers) ∪ seed) ∪ L.extra
    (∀ T ∈ os, ∀ e ∈ faceEdges T, ∀ f ∈ faceEdges T,
      e ∈ K → f ∈ K → e ≠ f → T ∈ core.map labels) →
    NoConflict physicalOfOwned (q.map (ownedAddress kind owner core)) := by
  dsimp only
  intro hCover
  let castKey (a : OwnedAddress d R) : (Offer × Option Edge) × Bool :=
    ((labels a.1.1,a.1.2.map resources),a.2)
  have hCastInj : Function.Injective castKey := by
    rintro ⟨⟨t,u⟩,b⟩ ⟨⟨s,v⟩,c⟩ H
    have H' : labels t = labels s ∧ u.map resources = v.map resources ∧ b = c := by
      simpa only [castKey,Prod.mk.injEq,and_assoc] using H
    obtain ⟨hTs,hUV,rfl⟩ := H'
    have ht := labels.injective hTs
    subst s
    have hu : u = v := by
      cases u <;> cases v
      · rfl
      · cases hUV
      · cases hUV
      · exact congrArg some (resources.injective (Option.some.inj hUV))
    rw [hu]
  have hEval (o : O × Bool) :
      castKey (ownedAddress kind owner core o) =
        coreOwnedClockKey (core.map labels) (P.kind o.1) (resources (owner o.1)) o.2 := by
    unfold castKey ownedAddress coreOwnedClockKey
    rw [← hLabels o.1]
    have hMem : labels (kind o.1) ∈ core.map labels ↔ kind o.1 ∈ core := by
      constructor
      · intro h
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
        exact (labels.injective he) ▸ hi
      · intro h
        exact Finset.mem_map.mpr ⟨kind o.1,h,rfl⟩
    simp only [hMem]
    by_cases hm : kind o.1 ∈ core <;> simp [hm]
  intro u hu v hv he
  obtain ⟨oc,hOc,rfl⟩ := List.mem_map.mp hu
  obtain ⟨pc,hPc,rfl⟩ := List.mem_map.mp hv
  obtain ⟨c,hC',heC,heF⟩ := hRead oc hOc
  obtain ⟨d',hD',heD,heG⟩ := hRead pc hPc
  have hInject := actual_core_owned_keys_injective_on_reads (Rep:=Bool) P offers (core.map labels)
    hCh roots hC hHost hCanon seed hSeed hEnabled hOff hRoots hCover
  apply hCastInj
  apply hInject
  · exact ⟨c,oc.1,hC',resources (owner oc.1),heC,heF,oc.2,hEval oc⟩
  · exact ⟨d',pc.1,hD',resources (owner pc.1),heD,heG,pc.2,hEval pc⟩
  · change (labels (kind oc.1),oc.2) = (labels (kind pc.1),pc.2)
    exact congrArg (fun a : Fin d × Bool => (labels a.1,a.2)) he

end
end JSP960.TrueFourCycle

