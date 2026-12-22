module

public import TrueFourCycleNativeUniqueCoreGateStep
@[expose] public section

/-! Eliminate all named-core gates in an actual finite clean physical
query by a directed recursive readout. The induction follows just
captured child blocks; it never assumes the query ran an ineligible
gate or a gate after an outside kill. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The reduced root at each step uses the full outside physical
query at that remaining depth, on the same physical clock bank. -/
def actualNamedPathReplay
    {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
    (p : OfferType os → ℝ) (ban : Finset Offer)
    (gate : Call Root g os B → Option (Address Root g os B)) :
    ℕ → Call Root g os B → ℝ → Bool
  | 0,_,_ => true
  | k+1,c,t =>
    if (timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1)
        (trimPhysicalReset ban B' c) t).2 then
      match gate c with
      | none => true
      | some o => if p o.2<t then !(actualNamedPathReplay (B':=B') p ban gate k (nextCall o) (p o.2)) else true
    else false

set_option maxHeartbeats 2500000 in
theorem actual_clean_named_path_replay
    {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (routed : Set (Call Root g os B))
    (gate : Call Root g os B → Option (Address Root g os B))
    (hCatalog : ∀ c∈routed, ∀ o, (o∈catalog c ∧ o.2.val∈ban) ↔ gate c=some o)
    (hClosed : ∀ c∈routed, ∀ o, gate c=some o → nextCall o∈routed)
    (k : ℕ) (t : ℝ) (c : Call Root g os B) (hc : c∈routed)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall k c t).1 ⊆full) :
    (timed (fun a=>p a.2) catalog nextCall k c t).2 =
      actualNamedPathReplay (B':=B') p ban gate k c t := by
  classical
  induction k generalizing c t with
  | zero => simp [actualNamedPathReplay,timed]
  | succ k ih =>
    let out := (timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1)
        (trimPhysicalReset ban B' c) t).2
    have hb := actual_clean_core_root_exact_split (B':=B') hinit seen seed full roots hCh hCa
      hCanon hAll hR hZero p hp k t c hBlock ban hBan hBanInternal
    change (timed _ _ _ _ _ _).2=true ↔ out=true ∧ _ at hb
    rw [actualNamedPathReplay]
    change (timed _ _ _ _ _ _).2 = (if out then _ else false)
    cases hOut : out
    · exact Bool.eq_false_iff.mpr fun h=>Bool.false_ne_true ((hb.mp h).1 ▸ hOut).symm
    · simp only [↓reduceIte]
      cases hGate : gate c with
      | none =>
        refine hb.mpr ⟨hOut, ?_⟩
        intro o ho hbo _
        have hImpossible := hGate.symm.trans ((hCatalog c hc o).mp ⟨ho,hbo⟩)
        cases hImpossible
      | some o =>
        have ho := (hCatalog c hc o).mpr hGate
        have hOne (z : Address Root g os B) (hz : z∈catalog c) (hB : z.2.val∈ban) : z=o :=
          Option.some.inj (((hCatalog c hc z).mp ⟨hz,hB⟩).symm.trans hGate)
        obtain ⟨hStep,hVisit⟩ := actual_clean_unique_named_gate_step (B':=B') hinit seen seed full roots
          hCh hCa hCanon hAll hR hZero p hp k t c hBlock ban hBan hBanInternal o ho.1 ho.2 hOne
          (physical_catalog_priorities_strict p hp c)
        by_cases ht : p o.2<t
        · simp only [ht,↓reduceIte]
          have hTail : (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).1⊆full :=
            fun z hz=>hBlock ((hVisit hOut ht).subset (List.mem_cons_of_mem _ hz))
          have hEq := ih (p o.2) (nextCall o) (hClosed c hc o hGate) hTail
          apply Bool.eq_iff_iff.mpr
          rw [hStep,Bool.not_eq_true']
          simp only [out] at hOut
          simp [hOut,ht,hEq]
        · simp only [ht,↓reduceIte]
          exact hStep.mpr ⟨hOut,fun h=>False.elim (ht h)⟩

end
end JSP960.TrueFourCycle

