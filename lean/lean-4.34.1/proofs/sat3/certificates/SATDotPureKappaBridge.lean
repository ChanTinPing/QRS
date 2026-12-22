module

public import SATDotPureKappaPrice
public import SATDotNumericCoverage
@[expose] public section

/-! Identify the common numerical chart back with exactly the physical
atom arrays and selected-prior polynomials in the pure moment estimates. -/
noncomputable section
namespace Response.SATSign.DotMoment.PureComparison
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval)
open NumericAxis
open Finset

def chartParam (r : Fin 3) : Parameters :=
  ⟨2^19,10^25,PurePrice.powers r,0,PurePrice.massUnits r,PurePrice.gramUnits r,PurePrice.epsUnits r⟩

def chartAtoms (r : Fin 3) : List Atom :=
  List.ofFn (fun i : Fin (PureTrial.dim r) =>
    let a := PureTrial.row r i
    ⟨a.1,a.2.1,a.2.2⟩)

def chartTerms (r : Fin 3) : List (ℕ×ℤ) := List.ofFn (PurePrice.term r)

private theorem sum_chart {A : Type} (xs : List A) (f : A → ℝ) :
    (∑ j : Fin xs.length, f xs[j.val]) = (xs.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

theorem physicalCross_agrees (r : Fin 3) (u : Input) :
    physicalCross (chartAtoms r) u = PureTrial.cross r u := by
  simp only [physicalCross,Fin.getElem_fin]
  rw [sum_chart (chartAtoms r) (fun z => oldPart z u.1.val*postPart z u.2.val),
    chartAtoms,List.map_ofFn,List.sum_ofFn,PureTrial.cross,atomMoment]
  apply sum_congr rfl
  intro i _
  change oldPart _ _ * postPart _ _ = _
  unfold oldPart postPart coordQ coeffU PureTrial.atom PureTrial.mass
    PhysicalEnergy.atom PhysicalEnergy.mass kernel rootPrice avoid stay
  simp only [Int.cast_natCast,div_eq_mul_inv,mul_inv]
  ring

theorem physicalPoly_agrees (r : Fin 3) (x : UnitInterval) :
    physicalPoly (chartTerms r) x = PurePrice.poly r x := by
  simp only [physicalPoly,Fin.getElem_fin]
  rw [sum_chart (chartTerms r) (fun z => ((z.2:ℝ)/10^12)*x.val^z.1),
    chartTerms,List.map_ofFn,List.sum_ofFn,PurePrice.poly]
  rfl

def Whole (r : Fin 3) : Prop :=
  ∃ ℓ : UnitInterval → ℝ, Measurable ℓ ∧ (∀ x, |ℓ x|≤100) ∧
    ∀ u : Input,
      u.2.val^(chartParam r).pPower*u.1.val^(chartParam r).xPower+
        slopeB (chartParam r).a*u.2.val^2-2*slopeB (chartParam r).b*physicalCross (chartAtoms r) u ≤
      physicalPoly (chartTerms r) u.1+(u.2.val-u.1.val)*ℓ u.1+errorE (chartParam r).eps

theorem cap_of_whole_on_box (r : Fin 3) {P : Response.ER.Law} {ν : ChannelLaw} {rate : ℝ}
    (hp : P ∈ SATModel.Field.Box) (regular : Regular P)
    (rate_pos : 0 < rate) (rate_hi : 2*rate ≤ 12.80036)
    (hcal : Calibrated P ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : PurePrice.base r ≤ mixed ν 2 0) (h : Whole r) :
    mixed ν (PurePrice.powers r) 0 < PurePrice.cap r := by
  obtain ⟨ℓ,hMeas,hL,hGrid⟩ := h
  refine PurePrice.cap_on_box r hp regular rate_pos rate_hi hcal hκ hM hMeas hL ?_
  intro u
  simpa only [chartParam,pow_zero,mul_one,slopeB,errorE,PurePrice.massPrice,
    PurePrice.gramPrice,PurePrice.epsPrice,physicalCross_agrees,physicalPoly_agrees] using hGrid u

theorem moment_two_nn (ν : ChannelLaw) : 0≤mixed ν 2 0 := by
  unfold mixed
  exact integral_nonneg (fun u =>
    mul_nonneg (pow_nonneg u.2.property.1 _) (pow_nonneg u.1.property.1 _))

#print axioms physicalCross_agrees
#print axioms physicalPoly_agrees
#print axioms cap_of_whole_on_box
end Response.SATSign.DotMoment.PureComparison
