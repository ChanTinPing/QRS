module

public import BookJointSurvivalChronologicalScan
public import BookJointSurvivalZeroAssembly
@[expose] public section

/-! Canonical root calls for an arbitrary set of positive seed edges.
The deterministic seed labels are included once, and each root tag is
a distinct seed edge, not one of the endpoints or one of the clocks. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity PhysicalInvocation ChronologicalScan
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

section Seed
variable {g : Graph} {os : List Offer} {B : ℕ} {F : Finset Edge}
abbrev SeedTag (F : Finset Edge) := {e : Edge // e ∈ F}

def seedEmbed (hF : F ⊆ g.toFinset) (e : SeedTag F) : HostEdge g := ⟨e.val,hF e.property⟩

noncomputable def seedTags (F : Finset Edge) : List (SeedTag F) :=
  (Finset.univ : Finset (SeedTag F)).toList

noncomputable def seedCalls (os : List Offer) (B : ℕ) (hF : F ⊆ g.toFinset) :
    List (Call (SeedTag F) g os B) :=
  (seedTags F).map fun e => rootCall e {seedEmbed hF e}

theorem seed_within (hF : F ⊆ g.toFinset) : F ⊆ within (extraSupport F) g.toFinset := by
  intro e he
  exact Finset.mem_filter.mpr ⟨hF he,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,
    Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩

theorem seed_single_focus (hF : F ⊆ g.toFinset) (e : SeedTag F) :
    physicalFocus {seedEmbed hF e} = {e.val} := by
  simp [physicalFocus,seedEmbed]

theorem seed_calls_focus (hF : F ⊆ g.toFinset) (c : Call (SeedTag F) g os B)
    (hc : c ∈ seedCalls os B hF) :
    (physicalCall c).focus = {c.root.val} ∧ (physicalCall c).parent = none ∧ c.history.back = [] := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
  simp [physicalCall,rootCall,History.empty,seed_single_focus]

theorem seed_calls_cover (hF : F ⊆ g.toFinset) (c : Call (SeedTag F) g os B)
    (hc : c ∈ seedCalls os B hF) : coversFocus (extraSupport F) (physicalCall c).focus := by
  rw [(seed_calls_focus hF c hc).1]
  intro e he
  obtain rfl := Finset.mem_singleton.mp he
  exact (Finset.mem_filter.mp (seed_within hF c.root.property)).2

theorem seed_calls_focus_subset (hF : F ⊆ g.toFinset) (c : Call (SeedTag F) g os B)
    (hc : c ∈ seedCalls os B hF) : (physicalCall c).focus ⊆ F := by
  rw [(seed_calls_focus hF c hc).1,Finset.singleton_subset_iff]
  exact c.root.property

theorem seed_calls_complete (hF : F ⊆ g.toFinset) (e : Edge) (he : e ∈ F) :
    ∃ c ∈ seedCalls os B hF, (physicalCall c).focus = {e} ∧ (physicalCall c).parent = none := by
  let tag : SeedTag F := ⟨e,he⟩
  let c : Call (SeedTag F) g os B := rootCall tag {seedEmbed hF tag}
  have hc : c ∈ seedCalls os B hF := by
    exact List.mem_map.mpr ⟨tag,by simp [seedTags],rfl⟩
  exact ⟨c,hc,(seed_calls_focus hF c hc).1,(seed_calls_focus hF c hc).2.1⟩

theorem seed_calls_nodup (hF : F ⊆ g.toFinset) : ((seedCalls os B hF).map Call.root).Nodup := by
  have hTags : (seedTags F).Nodup :=
    Finset.nodup_toList (Finset.univ : Finset (SeedTag F))
  simpa [seedCalls,rootCall,List.map_map,Function.comp_def] using hTags

theorem seed_calls_depth (hF : F ⊆ g.toFinset) (D : ℕ) (hD : D ≤ B+1)
    (c : Call (SeedTag F) g os B) (hc : c ∈ seedCalls os B hF) : D+c.history.back.length ≤ B+1 := by
  simpa [(seed_calls_focus hF c hc).2.2] using hD

noncomputable def seedTrace (hF : F ⊆ g.toFinset)
    (prio : Offer → ℝ) (D : ℕ) :
    List (Action (Call (SeedTag F) g os B) (Address (SeedTag F) g os B)) × Bool :=
  timedBook (fun o => prio o.2.val) catalog nextCall D 1 (seedCalls os B hF)

noncomputable def seedExtra (hinit : ∀ T ∈ os, Eligible g T) (_hF : F ⊆ g.toFinset)
    (xs : List (Action (Call (SeedTag F) g os B) (Address (SeedTag F) g os B))) : Finset Edge :=
  extraSnapshot (actualPresentation (SeedTag F) g os B hinit) F (extraSupport F) xs

theorem seed_extra_initial (hinit : ∀ T ∈ os, Eligible g T) (hF : F ⊆ g.toFinset) :
    seedExtra (B := B) hinit hF [] = within (extraSupport F) g.toFinset \ F := by
  simp [seedExtra,extraSnapshot,timelineVisits,invocations,listedBirthEdges,firstIntroductions,advance]

theorem actual_seed_trace_survives_iff (hinit : ∀ T ∈ os, Eligible g T)
    (hF : F ⊆ g.toFinset) (D : ℕ) (hg : g.Nodup)
    (prio : Offer → ℝ) (order : List Offer) (hOrder : order.Perm os)
    (hs : order.Pairwise (fun U T => prio U < prio T)) (hClock : ∀ T ∈ os, prio T < 1)
    (hRaw : ¬rawOfferWalkWithin os.toFinset prio D) :
    (seedTrace (os := os) (B := B) hF prio D).2 = true ↔
      survives F (scan g order).1 := by
  let P := actualPresentation (SeedTag F) g os B hinit
  let cs := seedCalls os B hF
  have hc : ∀ c ∈ cs, (P.data c).parent = none :=
    fun c hc => (seed_calls_focus hF c hc).2.1
  have h := timedBook_actual_of_exhaustion P hg prio order hOrder hs D 1 hClock cs hc
    (fun c _ => genuine_rawReach_excluded_by_offer_cap P prio D c 1 hRaw)
  change _ ↔ ∀ c ∈ cs, ∀ e ∈ (physicalCall c).focus, e ∈ (scan g order).1 at h
  change (timedBook (prio ∘ P.kind) P.catalog P.next D 1 cs).2 = true ↔ _
  rw [h]
  constructor
  · intro h e he
    obtain ⟨c,hc,hh,_⟩ := seed_calls_complete (os := os) (B := B) hF e he
    exact h c hc e (hh.symm ▸ Finset.mem_singleton_self e)
  · intro h c hc e he
    exact h e (seed_calls_focus_subset hF c hc he)

end Seed
end JSP960.BookJointSurvival.Timeline

