module

public import TrueFourCycleNativeEffectivePortLife
public import TrueFourCycleNativeStaticCatalogueRawCap
public import TrueFourCycleNativeEffectiveRoutedRawGuard
@[expose] public section

/-! A union bound for the actual occurrence-indexed shallow private
ports after the full logical pivot sum has been telescoped. No
replica doubling is needed on this single effective master array. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 12000000 in
theorem actual_effective_ports_private_raw_tail
    (ban : Finset Offer) (D : ℕ)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤D)
    {R : ℕ} (ports : Fin R→HostEdge g) (d : ℕ) :
    (PriorityClockLaw.clockMeasure clockMeasure)
      {x : EffectiveScopedBase g os B ban→ℝ | ∃ i,
        RawReach (effectivePortClock ban x (ports i)) catalog nextCall d
          (outsideSingleCall ban B (ports i)) 2}≤
      ((R*(3*D)^d : ℕ):ℝ≥0∞)*(d.factorial:ℝ≥0∞)⁻¹ := by
  classical
  let C := HostEdge g × Call Unit g (trimOffers os ban) B
  let O := HostEdge g × Address Unit g (trimOffers os ban) B
  let cat (c : C) : List O := (catalog c.2).map (fun a=>(c.1,a))
  let nxt (o : O) : C := (o.1,nextCall o.2)
  let key (o : O) : EffectiveScopedBase g os B ban := .inr o
  let good (c : C) := supportedFocus c.2
  let roots (i : Fin R) : C := (ports i,outsideSingleCall ban B (ports i))
  have hGood (i : Fin R) : good (roots i) := by
    change ({ports i}:Finset (HostEdge g)).card≤1
    simp
  have transfer {X : Type} (l : List X) (m : ℕ) (a b : DecidableEq X) :
      (@List.toFinset X a l).card ≤ m → (@List.toFinset X b l).card ≤ m := by
    rw [Subsingleton.elim a b]
    exact id
  have hWide (c : C) (hc : good c) : (cat c).toFinset.card≤3*D :=
    (list_image_to_finset_card_le (catalog c.2) (fun a : Address Unit g (trimOffers os ban) B=>(c.1,a))).trans
      (transfer (catalog c.2) (3*D) _ _ (actual_supported_catalogue_width hV D hX c.2 hc))
  have hNext : ∀ c,good c→∀ a∈cat c,good (nxt a) :=
    fun _ _ a _=>eager_child_supported a.2.1 a.2.2
  have hTail := actual_raw_catalogue_cutoff_mass cat nxt key good (3*D)
    (fun c hc => transfer (cat c) (3*D) _ _ (hWide c hc)) hNext
    roots hGood (fun _=>2) d
  refine (measure_mono (t:={x : EffectiveScopedBase g os B ban→ℝ | ∃ i,
    RawReach (x∘key) cat nxt d (roots i) (2:ℝ)}) ?_).trans hTail
  intro x hx
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,?_⟩
  let e := ports i
  have hLift (k : ℕ) (c : Call Unit g (trimOffers os ban) B) (t : ℝ)
      (hr : RawReach (effectivePortClock ban x e) catalog nextCall k c t) :
      RawReach (x∘key) cat nxt k (e,c) t := by
    induction k generalizing c t with
    | zero => trivial
    | succ k ih =>
      obtain ⟨a,ha,ht,hs⟩ := hr
      exact ⟨(e,a),List.mem_map.mpr ⟨a,ha,rfl⟩,ht,ih (nextCall a) _ hs⟩
  exact hLift d (outsideSingleCall ban B e) 2 hi

end
end JSP960.TrueFourCycle
