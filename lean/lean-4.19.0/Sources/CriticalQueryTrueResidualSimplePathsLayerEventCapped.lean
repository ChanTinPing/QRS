module

public import CriticalQueryTrueResidualSimplePathsLayerEvent
public import CriticalQueryTrueResidualSimplePathsSeedMassCapped
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} [Fintype Root] {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

def p3ExactCappedLayerEvent (focus : (Fin n×Fin n)→Root→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (S : Finset (Fin n×Fin n)) (r s : Root)
    (z x : Fin n) (σ D : ℝ) (s₀ a b c J : ℕ) (q : Fin n×Fin n) :
    Set (Address Root g os L→ℝ) :=
  if a+b≤J ∧ a+c≤J then p3ExactLayerEvent focus fuel t S r s z x σ D s₀ a b c q else ∅

theorem p3_exact_capped_layer_average_bound
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) (r s : Root)
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (S : Finset (Fin n×Fin n)) (z x : Fin n)
    (σ D : ℝ) (s₀ a b c J : ℕ)
    (hReg : ∀ q∈S,∀ r,Regular (physicalCall (p3LayerCall (L:=L) (os:=os) focus r q)))
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hM2 : (M:ℝ)≤2*D) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hD : 1≤D) (hS₀ : 4≤s₀)
    (hDen : (n:ℝ)^2*(t4CutP n)^3/2≤(S.card:ℝ))
    (hSite : ∀ q∈S,∀ X : Layout Root os L,
      (X.stem++X.left).length≤J → (X.stem++X.right).length≤J →
      (∃ get : Address Root g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus q X.r)) t (X.stem++X.left) ∧
        pathConditions get fuel (rootCall X.s (focus q X.s)) t (X.stem++X.right)) →
      SiteCalibrated X (focus q) D fuel) :
    let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
    let E := p3ExactCappedLayerEvent (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c J
    let d := a+b+c
    let H := (scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
    (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤
      p3AbortConstant s₀*(n:ℝ)^σ*((d:ℝ)+6)^2*(if d<s₀ then 2*D^d*t4CutP n else (4*D)^(d-s₀))*H := by
  classical
  dsimp only
  let W := p3ClosedLayer (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c
  let I := fun k=>p3_closed_layer_iff (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c k
  let E := p3ExactLayerEvent (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  let H := (scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  have hH : 0≤H := by
    unfold H
    have hh : 0≤2*timeBudget D :=
      mul_nonneg (by norm_num) (JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0)
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) (coeff_nonneg hh a))
      (coeff_nonneg hh b)) (coeff_nonneg hh c)
  by_cases hJ : a+b≤J ∧ a+c≤J
  · simp only [p3ExactCappedLayerEvent,ite_eq_left hJ]
    have hC := p3_seed_average_word_bucket_capped focus fuel hFuel t r s S W a b c J hJ.1 hJ.2 D hD0
      (fun q hq X _ _ hA hB hf=>hSite q hq X hA hB hf) (by
        intro k hk
        have H := ((I k).mp hk).2.1
        exact ⟨route_length _ _ _ H.1,route_length _ _ _ H.2.1,route_length _ _ _ H.2.2⟩)
      (fun k hk=>((I k).mp hk).2.2.1) E (fun _ _=>Subset.rfl)
    change (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤(W.card:ℝ)/(S.card:ℝ)*H at hC
    refine hC.trans (mul_le_mul_of_nonneg_right ?_ hH)
    exact p3_early_word_seed_ratio hw M hM focus r s fuel t S z x σ D s₀ a b c
      hReg hRange hM2 hn hp hD hS₀ hDen
  · simp only [p3ExactCappedLayerEvent,ite_eq_right hJ,measure_empty,ENNReal.toReal_zero,sum_const_zero,zero_div]
    change 0≤_ * H
    unfold p3AbortConstant
    split <;> positivity

end
end JSP960.TerminalDegreeAdaptive.ManySpines

