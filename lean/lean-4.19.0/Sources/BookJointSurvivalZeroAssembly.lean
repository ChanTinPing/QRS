module

public import BookJointSurvivalZeroMass
public import BookPrivateCavityBookLaw
@[expose] public section

/-! Assemble the canonical zero-extra mass with the verified product and
calibration of the actual private root law. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookPrivateCavity FirstRead MeasureTheory
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

noncomputable def canonicalZeroEvent (hinit : ∀ T ∈ os, Eligible g T)
    (tags : List Root) (focus : Root → Finset (CutEdge g)) (fuel : ℕ) (t : ℝ)
    (seed : Finset Edge) (seen : Finset ℕ) :
    Set (Tape (Address Root g os L) (OfferType os) ℝ) :=
  {x |
    ((Eager.book (fun o => catalog (nextCall o)) fuel (rootInput (L:=L) (os:=os) tags focus t)).run
      (fun o => x (.inr o.2))).2 = true ∧
    extraSnapshot (actualPresentation Root g os L hinit) seed seen
      (timedBook (fun o => x (.inr o.2)) catalog nextCall fuel t
        (tags.map fun tag => rootCall tag (focus tag))).1 = ∅}

theorem actual_zero_extra_mass_le_product
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hinit : ∀ T ∈ os, Eligible g T)
    (tags : List Root) (focus : Root → Finset (CutEdge g)) (fuel : ℕ) (t : ℝ)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hDistinct : tags.Nodup) (hDepth : fuel ≤ L+1)
    (hRoots : ∀ tag ∈ tags, coversFocus seen (physicalFocus (focus tag)))
    (hDis : ∀ tag ∈ tags, ∀ other ∈ tags, tag ≠ other →
      Disjoint (physicalFocus (focus tag)) (physicalFocus (focus other))) :
    PriorityClockLaw.clockMeasure μ (canonicalZeroEvent (L:=L) hinit tags focus fuel t seed seen) ≤
      ∏ tag ∈ tags.toFinset, (Measure.pi (fun _ : Address Root g os L => μ))
        (rootPass (rootCall tag (focus tag)) fuel t) := by
  let O := Address Root g os L
  let K := OfferType os
  let e : O ↪ (O ⊕ K) := ⟨Sum.inl,Sum.inl_injective⟩
  let A : Set (O → ℝ) :=
    {x | ((Eager.book (fun o => catalog (nextCall o)) fuel (rootInput (L:=L) (os:=os) tags focus t)).run x).2 = true}
  have hA : MeasurableSet A :=
    (eager_book_measurable (fun (get : O → ℝ) o => get o) (fun _ => measurable_pi_apply _)
      (fun o => catalog (nextCall o)) fuel (rootInput (L:=L) (os:=os) tags focus t)).event (fun q => q.2 = true)
  let cs : List (Call Root g os L) := tags.map fun tag => rootCall tag (focus tag)
  have hT : (cs.map Call.root).Nodup := by simpa [cs,List.map_map,Function.comp_def,rootCall] using hDistinct
  have h := actual_zero_extra_clock_mass μ hinit fuel t cs seed seen hCanon hSeed hEnabled hT
    (by intro c hc; obtain ⟨tag,_,rfl⟩ := List.mem_map.mp hc; simpa [rootCall,History.empty] using hDepth)
    (by intro c hc; obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp hc; exact hRoots tag ht)
    (by
      intro c hc d hd hnd
      obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp hc
      obtain ⟨other,hu,rfl⟩ := List.mem_map.mp hd
      exact hDis tag ht other hu (fun he => hnd (he ▸ rfl)))
  have hf : PriorityClockLaw.clockMeasure μ (canonicalZeroEvent (L:=L) hinit tags focus fuel t seed seen) ≤
      PriorityClockLaw.clockMeasure μ ((fun (x : Tape O K ℝ) o => x (e o)) ⁻¹' A) := by
    simpa [canonicalZeroEvent,cs,rootInput,A,e,Function.comp_def] using h
  rw [(clock_marginal_embedding μ e).measure_preimage hA.nullMeasurableSet] at hf
  rw [← canonical_private_book_product μ tags focus fuel t]
  exact hf

/-- Terminal zero-extra passes carry *all* the root survival factors;
no (r-Cj) loss and no unconditioned discard occur in this branch. -/
theorem actual_zero_extra_calibrated
    (hinit : ∀ T ∈ os, Eligible g T) (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (tags : List Root) (e : Root → CutEdge g) (fuel : ℕ)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ f ∈ g.toFinset, f.1 < f.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hDistinct : tags.Nodup) (hDepth : fuel ≤ L+1)
    (hRoots : ∀ tag ∈ tags, coversFocus seen (physicalFocus {e tag}))
    (hDis : ∀ tag ∈ tags, ∀ other ∈ tags, tag ≠ other →
      Disjoint (physicalFocus {e tag}) (physicalFocus {e other}))
    {D r δ B P : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hE : ∀ s ∈ Set.Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • ((physicalCatalog g os.toFinset hw).toPrivateIncidence
        (cutCatalog_incidence _ _ _)).transition D)‖ ≤ P)
    (hCount : ∀ f, (((physicalCatalog g os.toFinset hw).offers f).card : ℝ)/D ≤ B)
    (hForce : ∀ f, |1 - (((physicalCatalog g os.toFinset hw).offers f).card : ℝ)/D| ≤ δ)
    (hmin : ∀ f, 2 ≤ ((physicalCatalog g os.toFinset hw).offers f).card)
    (hSmall : P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)
    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      ((2 * (B * D))^fuel / (Nat.factorial (fuel+1) : ℝ)) ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    (PriorityClockLaw.clockMeasure clockMeasure
      (canonicalZeroEvent (L:=L) hinit tags (fun tag => {e tag}) fuel 1 seed seen)).toReal ≤
      (benchmark D 1 * (1+ε)) ^ tags.toFinset.card := by
  have hFuel : fuel = 0 ∨ fuel-1 ≤ L := Or.inr (by omega)
  have hU := actual_zero_extra_mass_le_product clockMeasure hinit tags (fun tag => {e tag})
    fuel 1 seed seen hCanon hSeed hEnabled hDistinct hDepth hRoots hDis
  have hBnd := (canonical_private_book_calibrated (L:=L) hw tags e fuel hFuel
    hD hr0 hr hδ hB hP hE hCount hForce hmin hSmall hε hε1).2
  let A : Set (Address Root g os L → ℝ) :=
    {x | ((Eager.book (fun o => catalog (nextCall o)) fuel
      (rootInput (L:=L) (os:=os) tags (fun tag => {e tag}) 1)).run x).2 = true}
  have hBack := canonical_private_book_product (L:=L) (os:=os) clockMeasure tags (fun tag => {e tag}) fuel 1
  change _ = _ at hBack
  rw [← hBack] at hU
  have hNE : (Measure.pi (fun _ : Address Root g os L => clockMeasure)) A ≠ ⊤ := measure_ne_top _ _
  have hMono := ENNReal.toReal_mono hNE hU
  have hQ : 0 < benchmark D 1 := benchmark_pos hD.le (by norm_num)
  have h := (div_le_iff₀ (pow_pos hQ _)).mp hBnd
  exact hMono.trans (by simpa only [mul_pow,mul_comm] using h)

end JSP960.BookJointSurvival.Timeline
