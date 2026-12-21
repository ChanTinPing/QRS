module

-- Uncompiled adjacent cell cancellation before annealed pricing.
public import TrueFourCycleHigherOffNativeLowSelect
public import TrueFourCycleAdjacentZeroExtraSelect
public import TrueFourCycleAdjacentOneExcessMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.FirstRead JSP960.CodegreeMomentAssembly MeasureTheory Set
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- True original-rank fixed-cell cancellation. No selected root, adaptive swap,
clock budget, or additional process law is an input. The remaining geometry
is deterministic and is supplied on the original accepted-prefix cell. -/
theorem adjacent_actual_rank_cell_paid {n s B : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) (S : Finset (Fin 4))
    (label : Fin s ≃ S) (hS : S.Nonempty) (k : ℕ) (corners : Fin 4↪ℕ)
    (hRim : ∀ i,higherOffPhysicalRim corners i=nativeRimEdges a b c d i)
    (hg : g.Nodup) :
    let os := (suffixCatalog T g).filter (fun U=> !nativeRimInternal a b c d U)
    let seen := Finset.univ.map corners
    let seed := within seen g.toFinset
    ∀ (hi : ∀ U∈os,Eligible g U)
      (roots : Fin s→Call Unit g os B) (_dummy : Call Unit g os B),
    os.Nodup →
    (∀ U∈os,enabled seed U=true) →
    (∀ i,(physicalCall (roots i)).parent=none) →
    (∀ i,(physicalCall (roots i)).focus={nativeRimEdges a b c d (label i).val}) →
    (∀ i,nativeRimEdges a b c d (label i).val∈seed) →
    (∀ i,coversFocus seen (physicalCall (roots i)).focus) →
    (∀ U∈os,faceEdges U⊆g.toFinset) →
    (∀ e∈g.toFinset,e.1<e.2) →
    let P := actualPresentation Unit g os B hi
    let X := OfferType os×Fin (s+1)→ℝ
    let G : Set X := {x | higherOffTerminalClockGate k x}
    let E : Set X := {x | 1≤(extraSnapshot P seed seen
      (mixedTrace P k (higherOffPhysicalJobs roots x))).card}
    |suffixCenteredMoment (suffixLaw T g) (nativeRimOffReadout T g a b c d) S| ≤
      ((PriorityClockLaw.clockMeasure clockMeasure) Gᶜ).toReal+
      ((PriorityClockLaw.clockMeasure clockMeasure) (G ∩ E)).toReal := by
  intro os seen seed hi roots dummy hos hEnabled hPar hFocus hLive hCov hHosts hCanon
    P X G E
  let tr (x : X) (j : Fin 4×Bool) :=
    (timed (higherOffSelectedGet Prod.snd x (if j.2 then higherOffActiveSlot label j.1 else 0))
      P.catalog P.next k (higherOffActiveRoot label roots dummy j.1) 1).1
  let p (x : X) := higherOffReplicaPlanFromTable (os:=os)
    (fun o : Address Unit g os B=>o.2.val) S 0 (higherOffActiveSlot label) (tr x)
  have hG : MeasurableSet G := higher_off_actual_clock_guard_measurable os k (s+1) (by omega)
  have hE : MeasurableSet E := adjacent_actual_first_excess_measurable hi roots k seed seen
  have hMeas : MeasurableFibers p := higher_off_literal_native_plan_fibers hi S label roots dummy k
  have hInv (x : X) : Function.Involutive (p x) :=
    higher_off_table_plan_involutive _ S 0 (higherOffActiveSlot label) (tr x)
  have hY (x : X) : JSP960.BookSingleSurvival.Continuous.readPerm (p x) x = x ∘ p x := by
    funext j
    exact JSP960.BookSingleSurvival.Continuous.readPerm_apply (p x) x j
  have hFields (x : X) (hx : x∈G) (hu : ∀ j,x j<1) (he : x∉E) :=
    let hLow : (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs roots x))).card < 1 :=
      Nat.lt_of_not_ge he
    let hPick := adjacent_zero_extra_native_low_selects hi S label roots dummy k corners seed hS rfl
      hEnabled (fun i=>by rw [hRim]; exact hFocus i) (fun i=>by rw [hRim]; exact hLive i)
      hCov hHosts hCanon x hLow
    hPick.elim (fun i hι => higher_off_selected_native_rank_fields hi S label roots dummy k
      seen seed hg hos (fun i=>nativeRimEdges a b c d (label i).val)
      hPar hFocus hCov hHosts hCanon (by rfl) x i hx hu hι)
  apply higher_off_native_rank_cell_debt T g a b c d S label G (G ∩ E) hG (hG.inter hE) p hMeas
  · intro x _
    exact hInv x
  · intro x hx
    rw [hY]
    obtain ⟨hA,hB,hC,_,_⟩ := hFields x hx.1 hx.2.1 (fun he => hx.2.2 ⟨hx.1,he⟩)
    refine ⟨hA,hB,?_⟩
    intro h
    apply hx.2.2
    refine ⟨hx.1,?_⟩
    have hYE : 1 ≤ (extraSnapshot P seed seen
        (mixedTrace P k (higherOffPhysicalJobs roots (x ∘ p x)))).card := h.2
    change 1 ≤ (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs roots x))).card
    change (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs roots (x ∘ p x)))).card =
      (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs roots x))).card at hC
    rw [hC] at hYE
    exact hYE
  · intro x hx
    rw [hY]
    exact (hFields x hx.1 hx.2.1 (fun he => hx.2.2 ⟨hx.1,he⟩)).2.2.2.1
  · intro x hx
    rw [hY]
    exact (hFields x hx.1 hx.2.1 (fun he => hx.2.2 ⟨hx.1,he⟩)).2.2.2.2

#print axioms adjacent_actual_rank_cell_paid
end
end JSP960.TrueFourCycle
