module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentLiteralOff
@[expose] public section

/-! Exact conditional rank law for a terminal pair of physical clocks.
The horizon cutoff is removed only on the a.e. unit support. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem physical_terminal_order_on_chamber
    {m : ℕ} {S : Finset Offer} (lab : Fin m≃S)
    (r : Fin m≃Fin m) (x : Fin m→ℝ)
    (hx : x∈PriorityClockLaw.chamber r) (hUnit : ∀ j,x j≤1) :
    openedOrder S.toList (rosterClock S (fun U=>x (lab.symm U))) 1=
      List.ofFn (fun j=>(lab (r j)).val) := by
  classical
  let clock := rosterClock S (fun U=>x (lab.symm U))
  have hData (U : S) : clock U.val=x (lab.symm U) := by
    simp [clock,rosterClock,U.property]
  let L := List.ofFn (fun j=>(lab (r j)).val)
  have hInj : Set.InjOn clock {U | U∈S.toList} := by
    intro A hA B hB he
    let A' : S := ⟨A,Finset.mem_toList.mp hA⟩
    let B' : S := ⟨B,Finset.mem_toList.mp hB⟩
    have hE : lab.symm A'=lab.symm B' :=
      (PriorityClockLaw.injective_of_chamber hx) (by rw [←hData A',←hData B']; exact he)
    exact congrArg Subtype.val (lab.symm.injective hE)
  have hL : L.Nodup :=
    List.nodup_ofFn.mpr (Subtype.val_injective.comp (lab.injective.comp r.injective))
  have hIff (U : Offer) : U∈L ↔ U∈S.toList := by
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact Finset.mem_toList.mpr (lab (r j)).property
    · intro h
      let u : S := ⟨U,Finset.mem_toList.mp h⟩
      exact List.mem_ofFn.mpr ⟨r.symm (lab.symm u),by simp [u]⟩
  have hMem (U : Offer) : U∈openedOrder S.toList clock 1 ↔ U∈L := by
    rw [mem_openedOrder,hIff]
    exact ⟨And.left,fun h=>⟨h,by
       simpa only [hData (⟨U,Finset.mem_toList.mp h⟩:S)] using
         hUnit (lab.symm ⟨U,Finset.mem_toList.mp h⟩)⟩⟩
  have hp := (List.perm_ext_iff_of_nodup
    (openedOrder_nodup S.nodup_toList clock 1) hL).mpr hMem
  let R (A B : Offer) := clock A < clock B ∨ A = B
  letI : IsAntisymm Offer R := ⟨by
    intro A B hAB hBA
    rcases hAB with hAB | hAB
    · rcases hBA with hBA | hBA
      · exact (lt_asymm hAB hBA).elim
      · exact hBA.symm
    · exact hAB⟩
  have hSorted : L.Pairwise R := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    refine Or.inl ?_
    simp only [hData, Equiv.symm_apply_apply]
    exact hx hij
  have hEqual : (openedOrder S.toList clock 1).Pairwise R :=
    (openedOrder_sorted S.nodup_toList clock hInj 1).imp Or.inl
  exact List.eq_of_perm_of_sorted hp hEqual hSorted

theorem physical_terminal_pair_moment_rank
    (all : Finset Offer) (g : Graph) (e f : Edge) (θ : ℝ→ℝ→ℝ) :
    let os := suffixCatalog all g
    let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
    rootMean clockMeasure (fun x=>
      θ (physicalRootFunction lab g e 1 x) (physicalRootFunction lab g f 1 x)) =
    mean (suffixLaw all g) (fun r=>
      θ (pind (e∈suffixTerminal all g r)) (pind (f∈suffixTerminal all g r))) := by
  classical
  intro os lab
  let L (x : Fin (Fintype.card (OfferType os))→ℝ) :=
    c4PhaseOrder (fun j=>(lab j).val) x
  let F (x : Fin (Fintype.card (OfferType os))→ℝ) :=
    θ (pind (e∈(scan g (L x)).1)) (pind (f∈(scan g (L x)).1))
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  unfold rootMean
  rw [integral_congr_ae (g:=F)]
  · apply integral_priority_with_label lab
    intro r x hr
    unfold F L suffixTerminal terminalGraph
    rw [phase_order_on_priority_chamber _ x r hr]
    rfl
  · exact (by
      filter_upwards [iid_clock_coordinates_unit (I:=Fin (Fintype.card (OfferType os))),
          PriorityClockLaw.ae_injective (I:=Fin (Fintype.card (OfferType os))) clockMeasure] with x hx hInj
      have hCh : x∈⋃ r : Fin (Fintype.card (OfferType os))≃Fin (Fintype.card (OfferType os)),
          PriorityClockLaw.chamber r := by
        rw [PriorityClockLaw.chamber_partition (Equiv.refl _)]
        exact hInj
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hCh
      have hO := physical_terminal_order_on_chamber lab r x hr (fun j=>(hx j).2)
      unfold physicalRootFunction offSurvival F L
      rw [hO,phase_order_on_priority_chamber _ x r hr])

theorem physical_terminal_pair_cov_rank
    (all : Finset Offer) (g : Graph) (e f : Edge) :
    let os := suffixCatalog all g
    let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
    rootCov clockMeasure (physicalRootFunction lab g e 1) (physicalRootFunction lab g f 1) =
      mean (suffixLaw all g) (fun r=>pind (e∈suffixTerminal all g r)*pind (f∈suffixTerminal all g r))-
        mean (suffixLaw all g) (fun r=>pind (e∈suffixTerminal all g r))*
        mean (suffixLaw all g) (fun r=>pind (f∈suffixTerminal all g r)) := by
  intro os lab
  unfold rootCov
  rw [physical_terminal_pair_moment_rank all g e f (·*·),
      physical_terminal_pair_moment_rank all g e f (fun x _=>x),
      physical_terminal_pair_moment_rank all g e f (fun _ y=>y)]

end
end JSP960.TrueFourCycle
