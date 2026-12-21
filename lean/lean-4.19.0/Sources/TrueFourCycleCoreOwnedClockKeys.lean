module

public import TrueFourCycleCoreBoundaryReads
@[expose] public section

/-! Owner-canonical logical clock keys. A kept physical core type is
named once per replica; an ordinary outside type is attributed to its
unique queried physical parent resource. This gives a first-read
injection on the actual visited support of a specified core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

def coreOwnedClockKey (coreTypes : Finset Offer) {Rep : Type*} (T : Offer) (e : Edge) (r : Rep) :
    (Offer × Option Edge) × Rep :=
  ((T,if T ∈ coreTypes then none else some e),r)

def physicalClockKey {Rep : Type*} (q : (Offer × Option Edge) × Rep) : Offer × Rep :=
  (q.1.1,q.2)

theorem actual_registered_focus_at_read
    (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    {c : C} {o : O} (ho : Action.read c o ∈ xs)
    {e : Edge} (he : e ∈ (P.data c).focus) :
    let L := hCh.birthLog P hHost hCanon hSeed
    e ∈ L.ordinary ∪ L.extra := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  have hE : L.enrolled = advance P seen xs := hCh.birthLog_enrolled P hHost hCanon hSeed
  have h := (hCh.read_focus_known_at_end P ho).2 e he
  rw [L.enrolled_partition]
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.focusInHost c e he),
    hE.symm ▸ h.1,hE.symm ▸ h.2⟩

/-- Distinct logical keys using one physical replica are impossible
on the actual observed ledger. The core-label rule is a check on a
specified core, not a declaration of independence on a random event. -/
theorem actual_core_owned_keys_injective_on_reads
    (P : Presentation O C g os) (offers coreTypes : Finset Offer)
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (roots : Set C) (hC : Causal P.next (roots,∅) xs)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed) {Rep : Type*} :
    let L := hCh.birthLog P hHost hCanon hSeed
    let K := (L.asResourceForest.retain (L.repairMarks offers) ∪ seed) ∪ L.extra
    (∀ T ∈ os, ∀ e ∈ faceEdges T, ∀ f ∈ faceEdges T,
      e ∈ K → f ∈ K → e ≠ f → T ∈ coreTypes) →
    Set.InjOn (physicalClockKey (Rep:=Rep))
      {q | ∃ c o, Action.read c o ∈ xs ∧ ∃ e ∈ (P.data c).focus,
          e ∈ faceEdges (P.kind o) ∧ ∃ r, q = coreOwnedClockKey coreTypes (P.kind o) e r} := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  let K₀ := L.asResourceForest.retain (L.repairMarks offers)
  let K := (K₀ ∪ seed) ∪ L.extra
  intro hCov q hq q' hq' hSame
  obtain ⟨c,o,ho,e,he,heF,r,rfl⟩ := hq
  obtain ⟨d,p,hp,f,hf,hfF,s,rfl⟩ := hq'
  have hKeys : P.kind o = P.kind p ∧ r = s := by
    simpa only [coreOwnedClockKey,physicalClockKey,Prod.mk.injEq] using hSame
  have hT := (P.sound c o (hCh.read_focus_known_at_end P ho).1).1
  obtain ⟨hT',rfl⟩ := hKeys
  by_cases hCore : P.kind o ∈ coreTypes
  · simp [coreOwnedClockKey,← hT',hCore]
  · have hEqual : e = f := by
      by_contra hNe
      have aux (a : Edge) (ha : a ∈ L.ordinary ∪ L.extra) (hA : a ∉ K) :
          a ∈ L.ordinary ∧ a ∉ seed ∧ a ∉ K₀ := by
        refine ⟨(Finset.mem_union.mp ha).resolve_right (fun h => hA (Finset.mem_union_right _ h)),?_,?_⟩
        · exact fun h => hA (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        · exact fun h => hA (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      by_cases heK : e ∈ K
      · by_cases hfK : f ∈ K
        · exact hCore (hCov _ hT e heF f (hT'.symm ▸ hfF) heK hfK hNe)
        · obtain ⟨hfO,hfS,hfX⟩ := aux f
            (actual_registered_focus_at_read P hCh hHost hCanon seed hSeed hp hf) hfK
          exact hNe (actual_offcore_contact_unique_across_boundary P offers hCh roots hC hHost
            hCanon seed hSeed hEnabled hOff hRoots hp ho hf he hfF heF hT'.symm hfO hfS hfX).symm
      · obtain ⟨heO,heS,heX⟩ := aux e
          (actual_registered_focus_at_read P hCh hHost hCanon seed hSeed ho he) heK
        exact hNe (actual_offcore_contact_unique_across_boundary P offers hCh roots hC hHost
          hCanon seed hSeed hEnabled hOff hRoots ho hp he hf heF hfF hT' heO heS heX)
    simp [coreOwnedClockKey,← hT',hEqual]

end
end JSP960.TrueFourCycle

