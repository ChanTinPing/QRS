module

public import CriticalQueryTrueResidualSimplePathsGridScanner
public import TerminalDegreeVisitMass
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival
open BookPrivateCavity BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors
open PathLayout LayoutDegrees PreparedCalibration LongBin WitnessMass OffPathEnvelope
open scoped Classical ENNReal List
noncomputable section
variable {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem p3_count_entered_sum (focus : Fin 3→Finset (HostEdge g)) (fuel : ℕ)
    (get : Address (Fin 3) g os L→ℝ) :
    (trialsTrace (pathThreeRootPlan focus 1) fuel get).countP degreeEntryBit=
      ∑ i : Fin 3,(canonicalVisits (rootCall i (focus i)) fuel 1 get).1.countP degreeEntryBit := by
  unfold pathThreeRootPlan trialsTrace
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
  simp [List.countP_append,Fin.sum_univ_three,add_assoc]

theorem p3_total_visit_cap
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (focus : Fin 3→Finset (HostEdge g)) (fuel J M : ℕ) (hFuel : fuel≤L+1)
    (hJ : J+1≤L+1)
    (hR : ∀ i,Regular (physicalCall (rootCall (os:=os) (L:=L) i (focus i))))
    (D : ℝ) (hD : 0<D) (hM' : (M:ℝ)≤2*D)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hSite : ∀ i (p : List (OfferType os)) (hp : p.length≤L+1),
      p.length≤J+1 → ∀ get : Address (Fin 3) g os L→ℝ,
      pathConditions get fuel (rootCall i (focus i)) 1 p → SiteCalibrated (singleLayout i p hp) focus D fuel) :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    (μ {get : Address (Fin 3) g os L→ℝ | (∀ o,get o∈Icc (0:ℝ) 1) ∧
      3*J<(trialsTrace (pathThreeRootPlan focus 1) fuel get).countP degreeEntryBit}).toReal≤
      3*((scale D)^7/(J+1:ℝ)) := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
  let E (i : Fin 3) : Set (Address (Fin 3) g os L→ℝ) :=
    {get | (∀ o,get o∈Icc (0:ℝ) 1) ∧ J<(canonicalVisits (rootCall i (focus i)) fuel 1 get).1.countP degreeEntryBit}
  have hCover (get : Address (Fin 3) g os L→ℝ)
      (h : (∀ o,get o∈Icc (0:ℝ) 1) ∧
        3*J<(trialsTrace (pathThreeRootPlan focus 1) fuel get).countP degreeEntryBit) :
        ∃ i : Fin 3,get∈E i := by
    by_contra hNo
    have hEach (i : Fin 3) : (canonicalVisits (rootCall i (focus i)) fuel 1 get).1.countP degreeEntryBit≤J :=
      Nat.le_of_not_gt (fun hn=>hNo ⟨i,h.1,hn⟩)
    have hSum := sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset (Fin 3)))=>hEach i)
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hSum
    exact (not_lt_of_ge ((p3_count_entered_sum focus fuel get).symm ▸ hSum)) h.2
  have hh := degree_measure_cover_real μ (Finset.univ : Finset (Fin 3))
      {get : Address (Fin 3) g os L→ℝ | (∀ o,get o∈Icc (0:ℝ) 1) ∧
        3*J<(trialsTrace (pathThreeRootPlan focus 1) fuel get).countP degreeEntryBit} E (by
    intro get hg
    obtain ⟨i,hi⟩:=hCover get hg
    exact mem_iUnion.mpr ⟨⟨i,mem_univ _⟩,hi⟩)
  refine hh.trans ?_
  have hQ (i : Fin 3) : (μ (E i)).toReal ≤(scale D)^7/(J+1:ℝ) :=
    degree_actual_visit_budget hw i focus fuel J M hFuel hJ (hR i) hD hM' hM (hSite i)
  exact (sum_le_sum fun i _=>hQ i).trans_eq (by simp)

end
end JSP960.TerminalDegreeAdaptive.ManySpines

