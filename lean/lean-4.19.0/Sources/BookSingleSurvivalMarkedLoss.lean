module

public import BookSingleSurvivalMarkedCover
@[expose] public section

/-! # The true shared-clock book pays a normalized finite marked union -/
namespace JSP960.BookSingleSurvival.MarkedLoss
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open Catalog Visits Eager Observable Replay ContinuousConditioning BlockAssembly
open ConcreteBlocks FirstKeep MarkedCover LongBin MarkedReplay JSP960.BookJointSurvival
open scoped ENNReal BigOperators List
universe u
noncomputable section

variable {J : Type u} [Fintype J] [DecidableEq J]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address (Tags J) g os L) := Classical.decEq _

def kind (o : Address (Tags J) g os L) : OfferType os := o.2

omit [Fintype J] [DecidableEq J] in
theorem conflict_kind_iff (w : List (Address (Tags J) g os L)) :
    NoConflict (kind (J:=J) (g:=g) (os:=os) (L:=L)) w ↔
      NoConflict (fun o : Address (Tags J) g os L => o.2.1) w := by
  constructor
  · intro h x hx y hy he
    exact h x hx y hy (Subtype.ext he)
  · intro h x hx y hy he
    exact h x hx y hy (congrArg Subtype.val he)

theorem afterAll_probability
    (ret : ∀ i : Owner (Tags J) os, Set (TapeAt (g:=g) (L:=L) i))
    (hret : ∀ i, law (g:=g) (L:=L) i (ret i) ≠ 0) :
    IsProbabilityMeasure (afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i) ret) := by
  let μ := Measure.pi (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i)
  have hp : μ (allKeep ret) ≠ 0 := by
    rw [allKeep,Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hret i)
  refine ⟨?_⟩
  rw [afterAll_apply _ _ _ MeasurableSet.univ,Set.univ_inter,
    ENNReal.div_self hp (measure_ne_top _ _)]

/-- Full survival lower bound on a fixed calibrated handoff graph,
using the actual marked replay union directly. No independence
across distinct marks is assumed. -/
theorem shared_book_lower_of_marked_budget
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (hinit : ∀ T ∈ os, Eligible g T)
    (fuel d n : ℕ) (hf : fuel ≤ L) (t : ℝ)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hKeep : ∀ i : Owner (Tags J) os, law (g:=g) (L:=L) i
      (blockKeep allTags (realRootFocus u v tip hBook) fuel t i) ≠ 0)
    (budget : ℝ≥0∞)
    (hBudget :
      let ν := afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i)
        (blockKeep allTags (realRootFocus u v tip hBook) fuel t)
      ∑ r : Tags J, ∑ s : Tags J,
        ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
            (Nat.succ_le_succ hf) t) ≤ budget) :
    (Measure.pi (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i))
      (allKeep (blockKeep allTags (realRootFocus u v tip hBook) fuel t)) * (1-budget) ≤
    (Measure.pi (fun _ : OfferType os => clockMeasure))
       {get : OfferType os → ℝ |
          ((book (fun (o : Address (Tags J) g os L) => Catalog.catalog (nextCall o)) (fuel+1)
             (rootInput allTags (realRootFocus u v tip hBook) t)).run (fun o => get o.2)).2 = true} := by
  classical
  let focus := realRootFocus u v tip hBook
  let W := book (fun (o : Address (Tags J) g os L) => Catalog.catalog (nextCall o))
    (fuel+1) (rootInput allTags focus t)
  let ret := blockKeep (L:=L) (os:=os) allTags focus fuel t
  let ν := afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i) ret
  let bad : Set (∀ i : Owner (Tags J) os, TapeAt (g:=g) (L:=L) i) :=
    {x | ¬NoConflict kind (W.run (flatten firstBlock x)).1}
  have hbad : MeasurableSet bad := book_run_event_measurable _ _ _ (flatten firstBlock)
    (flatten_coord_measurable firstBlock) (fun r => ¬NoConflict kind r.1)
  let E (r s : Tags J) := markedPairEvent (os:=os) u v huv tip hInj away hBook r s
    (fuel+1) d n (Nat.succ_le_succ hf) t
  have hSub : bad ∩ unitTapes ⊆ ⋃ r, ⋃ s, E r s := by
    intro x hx
    have hF := fun ha => hx.1 ((conflict_kind_iff _).mpr ha)
    obtain ⟨r,s,_,hg⟩ := full_book_covers u v huv tip hInj away hBook hinit (fuel+1) d n
      (Nat.succ_le_succ hf) t x hx.2 hVert hF
    exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨s,hg⟩⟩
  have hProb : ν bad ≤ budget := by
    calc
      _ = ν (bad ∩ unitTapes) := (measure_inter_conull (unit_conull_afterAll ret)).symm
      _ ≤ ν (⋃ r, ⋃ s, E r s) := measure_mono hSub
      _ ≤ ∑' r, ν (⋃ s, E r s) := measure_iUnion_le _
      _ ≤ ∑ r : Tags J, ∑ s : Tags J, ν (E r s) := by
        rw [tsum_fintype]
        apply Finset.sum_le_sum
        intro r _
        simpa only [tsum_fintype] using (measure_iUnion_le (μ:=ν) (E r))
      _ ≤ _ := hBudget
  have hOK : allKeep ret \ bad =
      {x | (W.run (flatten firstBlock x)).2 = true ∧ NoConflict kind (W.run (flatten firstBlock x)).1} := by
    ext x
    simp [bad, ← book_positive_iff_blockKeep allTags focus t fuel hf x,W,ret]
  have hmass := good_mass_ge_relative (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i)
    ret hKeep (fun i => blockKeep_measurable allTags focus fuel t i) bad hbad budget hProb
  rw [hOK] at hmass
  exact hmass.trans (grouped_eager_lower clockMeasure firstBlock kind
    (fun o => Catalog.catalog (nextCall o)) (fuel+1) (rootInput allTags focus t))

end
end JSP960.BookSingleSurvival.MarkedLoss

