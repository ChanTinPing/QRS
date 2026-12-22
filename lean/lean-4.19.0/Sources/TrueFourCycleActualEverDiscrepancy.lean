module

public import TrueFourCycleActiveIncidenceBudget
public import TrueFourCycleTrueSharedClockOrder
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! The physical variable entering the late-noise argument is the
number of resources that ever differ. It is exactly the union of
active triangles on the single resample schedule, not a path-count
proxy. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival.FirstRead MeasureTheory
open scoped BigOperators
noncomputable section
variable {E : Type*} [DecidableEq E]

def everDeleteDifference : (Finset E × Finset E) → List (SharedDeleteMark E) → Finset E
  | G, [] => actualDeleteDifference G
  | G,T::Ts => actualDeleteDifference G ∪ everDeleteDifference (commonDeleteStep G T) Ts

theorem ever_delete_difference_exact_union (G : Finset E × Finset E)
    (L : List (SharedDeleteMark E)) :
    everDeleteDifference G L =
      actualDeleteDifference G ∪ usedDeleteFaces (actualActiveDeleteTrace G L) := by
  induction L generalizing G with
  | nil => simp [everDeleteDifference,usedDeleteFaces,actualActiveDeleteTrace]
  | cons T L ih =>
    let G' := commonDeleteStep G T
    have hU := true_delete_difference_grows_only_at_active_marks G T
    rw [everDeleteDifference,ih]
    by_cases hA : acceptLeft G.1 T ≠ acceptRight G.2 T
    · have hIncl : actualDeleteDifference G' ⊆ actualDeleteDifference G ∪ T.faces := by
        simpa [G',hA] using hU
      have hIn : T.faces ⊆ actualDeleteDifference G ∪ actualDeleteDifference G' :=
        fun e he => active_face_is_ever_discrepant G T hA e he
      have hEq : actualDeleteDifference G ∪ actualDeleteDifference G' =
          actualDeleteDifference G ∪ T.faces := by
        exact Finset.Subset.antisymm
          (Finset.union_subset Finset.subset_union_left hIncl)
          (Finset.union_subset Finset.subset_union_left hIn)
      change actualDeleteDifference G ∪ (actualDeleteDifference G' ∪ _) = _
      rw [←Finset.union_assoc,hEq]
      simp only [actualActiveDeleteTrace,ite_eq_left hA,usedDeleteFaces_cons,Finset.union_assoc]
    · have hIncl : actualDeleteDifference G' ⊆ actualDeleteDifference G := by
        simpa [G',hA] using hU
      have hEq : actualDeleteDifference G ∪ actualDeleteDifference G'=actualDeleteDifference G :=
        Finset.union_eq_left.mpr hIncl
      change actualDeleteDifference G ∪ (actualDeleteDifference G' ∪ _) = _
      rw [←Finset.union_assoc,hEq]
      simp [actualActiveDeleteTrace,hA]


theorem physical_ever_cost_bound {d : ℕ}
    (n : ℕ) (g : Graph) (hg : g.Nodup) (hCanon : Canonical g)
    (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) (hx : Function.Injective x) :
    c4PhaseRepivot n d g label i x ≤
      (everDeleteDifference (g.toFinset,g.toFinset) (trueResampleSchedule label i x)).card := by
  let A := (scan g (c4PhaseOrder label (hybrid x d))).1
  let B := (scan g (c4PhaseOrder label (hybrid (pointSwap i x) d))).1
  let F := c4PhaseHost n A
  let G := c4PhaseHost n B
  have hA : Canonical A := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  have hB : Canonical B := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  let U := (F\G)∪(G\F)
  let V := (A.toFinset\B.toFinset)∪(B.toFinset\A.toFinset)
  have hCard : U.card≤V.card := by
    apply Finset.card_le_card_of_injOn (rawPhysicalFinEdge n)
    · intro q hq
      simpa only [U,V,F,G,Finset.mem_coe,Finset.mem_union,Finset.mem_sdiff,
        mem_c4_phase_host_physical_iff n A hA,mem_c4_phase_host_physical_iff n B hB] using hq
    · exact (rawPhysicalFinEdge_injective n).injOn
  have hDis : Disjoint (F\G) (G\F) := by
    apply Finset.disjoint_left.mpr
    intro q hf hg'
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_sdiff.mp hg').1
  have hEq : U.card=(F\G).card+(G\F).card := Finset.card_union_of_disjoint hDis
  let L := trueResampleSchedule label i x
  have hFin := true_final_difference_in_discrepant_union (g.toFinset,g.toFinset) L
  have hF : (L.foldl commonDeleteStep (g.toFinset,g.toFinset)) = (A.toFinset,B.toFinset) :=
    true_shared_clock_schedule_projection g hg label i x hx
  rw [hF,←ever_delete_difference_exact_union] at hFin
  have hc : V.card≤(everDeleteDifference (g.toFinset,g.toFinset) L).card :=
    Finset.card_le_card hFin
  have hAll := hCard.trans hc
  rw [hEq] at hAll
  change (((F\G).card+(G\F).card:ℕ):ℝ) ≤ _
  exact_mod_cast hAll

def c4ResampledEverCost {d : ℕ} (g : Graph) (label : Fin d → Offer) (i : Fin d)
    (x : RawTwoTape d) : ℝ :=
  (everDeleteDifference (g.toFinset,g.toFinset) (trueResampleSchedule label i x)).card

theorem c4_resampled_ever_cost_measurable {d : ℕ} (g : Graph) (label : Fin d → Offer) (i : Fin d) :
    Measurable (c4ResampledEverCost g label i) := by
  let cmp : RawTwoTape d → ((Fin d × Bool) × (Fin d × Bool) → Bool) :=
    fun x uv => decide (x uv.1≤x uv.2)
  have hcmp : MeasurableFibers cmp := by
    intro v
    simp only [cmp,funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro uv
    cases h : v uv
    · simpa [h] using measurableSet_lt (measurable_pi_apply uv.2) (measurable_pi_apply uv.1)
    · simpa [h] using measurableSet_le (measurable_pi_apply uv.1) (measurable_pi_apply uv.2)
  intro U _
  exact hcmp.event (fun w => ((((twoClockRoster i).mergeSort (fun a b => w (a,b))).map
    (trueFlaggedMark label i) |> everDeleteDifference (g.toFinset,g.toFinset)).card:ℝ)∈U)

theorem c4_resampled_ever_cost_cap {d : ℕ} (g : Graph) (label : Fin d → Offer) (i : Fin d)
    (x : RawTwoTape d) :
    |c4ResampledEverCost g label i x|≤3*((d:ℝ)+1) := by
  let L := trueResampleSchedule label i x
  let A := actualActiveDeleteTrace (g.toFinset,g.toFinset) L
  have hB : ∀ T∈L,T.faces.card≤3 := by
    intro T hT
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hT
    exact (JSP960.RemovalTerminalLaw.card_offerEdges (label j.1)).le
  have hL : L.length=d+1 := by
    unfold L trueResampleSchedule twoClockOrder
    rw [List.length_map,(List.mergeSort_perm _ _).length_eq]
    simp [twoClockRoster]
  have ha : A.length≤d+1 := by
    rw [←hL]
    exact (actualActiveDeleteTrace_sublist (g.toFinset,g.toFinset) L).length_le
  have hB := (usedDeleteFaces_card_le A 3 (fun T hT => hB T
    ((actualActiveDeleteTrace_sublist (g.toFinset,g.toFinset) L).subset hT))).trans
      (Nat.mul_le_mul_left _ ha)
  unfold c4ResampledEverCost
  change |((everDeleteDifference (g.toFinset,g.toFinset) L).card:ℝ)|≤_
  rw [abs_of_nonneg (Nat.cast_nonneg _),ever_delete_difference_exact_union]
  simp only [actualDeleteDifference,Finset.sdiff_self,Finset.empty_union]
  exact_mod_cast hB

open JSP960.BookPrivateCavity.SameM
attribute [local instance] c4Sym2Fintype

theorem actual_suffix_c4_variance_from_ever_discrepancy
    (n d : ℕ) (g : Graph) (hg : g.Nodup) (hCanon : Canonical g)
    (label : Fin d → Offer) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p Δ Q : ℝ} (hp : 0≤p) (hp1 : p≤1) (hΔ : 0≤Δ) (hQ : 0≤Q)
    (hDeg : ∀ a,observedDegree (terminalEdgeMask (c4PhaseHost n g)) a≤Δ)
    (hCodeg : ∀ a b,a≠b →
      (∑ c,edgeWeight (terminalEdgeMask (c4PhaseHost n g)) a c*
        edgeWeight (terminalEdgeMask (c4PhaseHost n g)) c b)≤Q)
    (budget : Fin d → ℝ)
    (hMoment : ∀ i,(∫ x,(c4ResampledEverCost g label i x)^2 ∂(PriorityClockLaw.clockMeasure μ))
      ≤budget i) :
    let R := Δ+(n:ℝ)*p
    let K := Q+2*Δ*p+(n:ℝ)*p^2
    let F := c4PhaseScore n d g label p
    (∫ x,(F x-rootMean μ F)^2 ∂(PriorityClockLaw.clockMeasure μ)) ≤
      (R*(K+4))^2/2 * ∑ i,budget i := by
  intro R K F
  apply actual_suffix_c4_variance_from_cascade n d g label μ hp hp1 hΔ hQ hDeg hCodeg budget
  intro i
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have intSq {f : RawTwoTape d → ℝ} (hM : Measurable f) {b : ℝ}
      (hf : ∀ x,|f x|≤b) : Integrable (fun x => (f x)^2) ν := by
    apply integrate_bounded_real ν (hM.pow_const 2) (b^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  have hRep (x : RawTwoTape d) :
      |c4PhaseRepivot n d g label i x|≤2*(Fintype.card (Sym2 (Fin n)):ℝ) := by
    let G := c4PhaseOutput n d g label (hybrid x d)
    let K := c4PhaseOutput n d g label (hybrid (pointSwap i x) d)
    have h1 := (G\K).card_le_univ
    have h2 := (K\G).card_le_univ
    change |(((G\K).card+(K\G).card:ℕ):ℝ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hh : (G\K).card+(K\G).card≤2*(Fintype.card (Sym2 (Fin n))) := by omega
    exact_mod_cast hh
  have hAE : ∀ᵐ x ∂ν, (c4PhaseRepivot n d g label i x)^2≤(c4ResampledEverCost g label i x)^2 :=
    (PriorityClockLaw.ae_injective μ).mono (fun x hx =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (physical_ever_cost_bound n g hg hCanon label i x hx) 2)
  exact (integral_mono_ae (intSq (c4_phase_repivot_measurable n d g label i) hRep)
    (intSq (c4_resampled_ever_cost_measurable g label i) (c4_resampled_ever_cost_cap g label i)) hAE).trans
    (hMoment i)


end
end JSP960.TrueFourCycle

