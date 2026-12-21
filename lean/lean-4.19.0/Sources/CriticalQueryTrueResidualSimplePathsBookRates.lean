module

public import CriticalQueryTrueResidualSimplePathsRates
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Eager Replay
open BookPrivateCavity PreparedCalibration
open scoped Classical ENNReal
noncomputable section
variable {I : Type} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem p3_continuous_book_certificate
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (i : I) (focus : Fin 3→Finset (HostEdge g)) (fuel J : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (q ε : ℝ)
    :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    let P := (μ {x|((book (fun o=>catalog (nextCall o)) fuel
      (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus (1:ℝ))).run x).2=true}).toReal
    ((1-4*ε)*q^3≤P ∧ P≤(1+4*ε)*q^3) →
    let chk := p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S
    let abort := (μ {z | chk z=none}).toReal
    (1-4*ε)*q^3-abort ≤ (μ {z | chk z=some true}).toReal ∧
    (μ {z | chk z≠some false}).toReal ≤ (1+4*ε)*q^3+abort := by
  dsimp only
  intro h
  let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
  let chk := p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S
  let truth : Set (Address (Fin 3) g os L→ℝ) :=
    {z | p3CanonicalTruth (p3PlanCalls focus) fuel 1 z=true}
  let Low : Set (Address (Fin 3) g os L→ℝ) := {z | chk z=some true}
  let Up : Set (Address (Fin 3) g os L→ℝ) := {z | chk z≠some false}
  let Bad : Set (Address (Fin 3) g os L→ℝ) := {z | chk z=none}
  have hEq : truth={z | ((book (fun o=>catalog (nextCall o)) fuel
      (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus (1:ℝ))).run z).2=true} := by
    ext z
    exact p3_canonical_truth_book focus fuel 1 z
  have hcal : (1-4*ε)*q^3≤(μ truth).toReal ∧ (μ truth).toReal≤(1+4*ε)*q^3 := by
    rw [hEq]
    exact h
  have hlo : truth⊆Low∪Bad := by
    intro z hz
    change p3CanonicalTruth (p3PlanCalls focus) fuel 1 z=true at hz
    cases he : chk z with
    | none => exact Or.inr he
    | some b =>
      have hb := p3_plan_checked_sound i (p3PlanCalls focus) fuel J 1 S z b he
      exact Or.inl (he.trans (congrArg some (hb.symm.trans hz)))
  have hup : Up⊆truth∪Bad := by
    intro z hz
    change chk z≠some false at hz
    cases he : chk z with
    | none => exact Or.inr he
    | some b =>
      cases b with
      | false => exact (hz he).elim
      | true => exact Or.inl (p3_plan_checked_sound i (p3PlanCalls focus) fuel J 1 S z true he)
  have hL := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hlo)).trans
    (degree_measure_union_real μ Low Bad)
  have hU := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hup)).trans
    (degree_measure_union_real μ truth Bad)
  exact ⟨sub_le_iff_le_add.mpr (hcal.1.trans hL),hU.trans (add_le_add_right hcal.2 _)⟩

theorem p3_grid_book_certificate
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (i : I) (focus : Fin 3→Finset (HostEdge g)) (fuel J m : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (q ε : ℝ)
    :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    let P := (μ {x|((book (fun o=>catalog (nextCall o)) fuel
      (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus (1:ℝ))).run x).2=true}).toReal
    ((1-4*ε)*q^3≤P ∧ P≤(1+4*ε)*q^3) →
    let h := (μ {z | p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S z=none}).toReal
    let e := (Fintype.card (Address (Fin 3) g os L):ℝ)^2/(m+1:ℝ)
    let chk := fun z : Address (Fin 3) g os L→Fin (m+1)=>
      p3PlanChecked i (p3PlanCalls focus) fuel J (Fin.last (m+1)) S (fun a=>Fin.castSucc (z a))
    (1-4*ε)*q^3-h-e≤probability (gridLaw m) (fun z=>chk z=some true) ∧
    probability (gridLaw m) (fun z=>chk z≠some false)≤(1+4*ε)*q^3+h+e := by
  dsimp only
  intro h
  have hM := p3_continuous_book_certificate i focus fuel J S q ε h
  have l := (abs_le.mp (p3_private_plan_grid_probability i (p3PlanCalls focus)
    fuel J m S (·=some true))).1
  have u := (abs_le.mp (p3_private_plan_grid_probability i (p3PlanCalls focus)
    fuel J m S (·≠some false))).2
  dsimp only at hM
  exact ⟨by linarith [hM.1],by linarith [hM.2]⟩

theorem p3_private_book_from_actual_calibrated_product
    (focus : Fin 3→Finset (HostEdge g)) (fuel : ℕ) (q ε : ℝ)
    (hq : 0≤q) (he : 0≤ε) (he' : ε≤1/4)
    (h : let M := ∏ j : Fin 3,(callMass (rootCall (os:=os) (L:=L) j (focus j)) fuel 1).toReal
      (1-ε)^3*q^3≤M ∧ M≤(1+ε)^3*q^3) :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    let P := (μ {x|((book (fun o=>catalog (nextCall o)) fuel
      (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus (1:ℝ))).run x).2=true}).toReal
    (1-4*ε)*q^3≤P ∧ P≤(1+4*ε)*q^3 := by
  dsimp only at h ⊢
  let tags := List.ofFn (id : Fin 3→Fin 3)
  have ht : tags.toFinset=(univ : Finset (Fin 3)) := by
    ext i
    fin_cases i <;> simp [tags]
  have hh := canonical_private_book_product (g:=g) (os:=os) (L:=L) clockMeasure tags focus fuel 1
  dsimp only at hh
  rw [ht] at hh
  change (Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure))
       {x|((book (fun o=>catalog (nextCall o)) fuel (rootInput tags focus (1:ℝ))).run x).2=true}=_
     at hh
  rw [←show tags=List.ofFn (id : Fin 3→Fin 3) from rfl,hh,ENNReal.toReal_prod]
  have hL : 1-4*ε≤(1-ε)^3 := by
    have h := mul_nonneg (sq_nonneg ε) (show 0≤3-ε by linarith)
    nlinarith only [he,h]
  have hU : (1+ε)^3≤1+4*ε := by
    have h₁ := mul_le_mul_of_nonneg_right he' he
    have h₂ := mul_le_mul_of_nonneg_right he' (sq_nonneg ε)
    nlinarith only [h₁,h₂,he]
  exact ⟨(mul_le_mul_of_nonneg_right hL (pow_nonneg hq _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hU (pow_nonneg hq _))⟩

#print axioms p3_grid_book_certificate
end
end JSP960.TerminalDegreeAdaptive.ManySpines

