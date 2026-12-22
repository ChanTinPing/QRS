module

public import TrueFourCycleNativeEffectiveSourceAssembly
public import TrueFourCycleNativeNeutralClosure
@[expose] public section

/-! Restore the actual connected three-root source from the two
distinct-root half-braces. The second coefficient is the actual
marginal of the omitted root, bounded by one; its neutral passive
query is at time zero, not a newly independent root. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeNeutralRootPerm : Equiv.Perm (Fin 3) :=
  (Equiv.swap (1:Fin 3) 2).trans (Equiv.swap 0 1)

@[simp] theorem nativeNeutralRootPerm_zero : nativeNeutralRootPerm 0=1 := by decide
@[simp] theorem nativeNeutralRootPerm_one : nativeNeutralRootPerm 1=2 := by decide
@[simp] theorem nativeNeutralRootPerm_two : nativeNeutralRootPerm 2=0 := by decide

def nativeNeutralHorizons (t : Fin 3→ℝ) : Fin 3→ℝ := ![t 1,t 2,0]

def nativeDisabledConnectedAtPrefix (n : ℕ) (T : Offer)
    (root : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
    let F (j : Fin 3) := physicalRootFunction lab G (root j).val (t j)
    rootTripleConnected clockMeasure (F 0) (F 1) (F 2)
  else 0

def nativeDisabledFirstMeanAtPrefix (n : ℕ) (T : Offer)
    (root : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
    rootMean clockMeasure (physicalRootFunction lab G (root 0).val (t 0))
  else 0

theorem native_disabled_first_mean_abs_le (n : ℕ) (T : Offer)
    (root : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : |nativeDisabledFirstMeanAtPrefix n T root t h|≤1 := by
  unfold nativeDisabledFirstMeanAtPrefix
  dsimp only
  split
  next _ =>
    unfold rootMean
    let G := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog (physicalCompleteOffers n) G T
    let lab : Fin (Fintype.card (OfferType os)) ≃ OfferType os := (Fintype.equivFin _).symm
    let f := physicalRootFunction lab G (root 0).val (t 0)
    let μ : Measure (Fin (Fintype.card (OfferType os))→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
    have hb := physicalRootFunction_abs_bound lab G (root 0).val (t 0)
    have hI := integrate_bounded_real μ (measurable_physicalRootFunction lab G (root 0).val (t 0)) 1 hb
    change |∫ x,f x ∂μ| ≤ 1
    calc
      _ ≤ ∫ x,|f x| ∂μ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) f)
      _ ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono hI.abs (integrable_const (1:ℝ)) hb
      _ = _ := by simp
  next _ => simp

theorem native_connected_is_two_original_half_braces (n : ℕ) (T : Offer)
    (root : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeDisabledConnectedAtPrefix n T root t h=
      nativePhysicalHalfBraceAtPrefix n T root t h+
      nativeDisabledFirstMeanAtPrefix n T root t h*
        nativePhysicalHalfBraceAtPrefix n T (root∘nativeNeutralRootPerm) (nativeNeutralHorizons t) h := by
  classical
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let F (j : Fin 3) := physicalRootFunction phys.symm G (root j).val (t j)
  let Z := physicalRootFunction phys.symm G (root 0).val 0
  by_cases hG : traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T
  · have he := eligible_iff_edges.mp hG.2 (root 0).val (mem_faceEdges.mp (root 0).property)
    have hx := rootTripleConnected_eq_three_distinct_clock_braces phys.symm G
      (fun j=>(root j).val) t he
    change rootTripleConnected clockMeasure (F 0) (F 1) (F 2)=
      (1/2:ℝ)*(∑ i : Fin (Fintype.card (OfferType os)),
        ((∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape phys.symm x) ∂ν)+
          (rootMean clockMeasure (F 0))*(∫ x,activePassiveBrace i (F 1) (F 2) Z
            (braceTape phys.symm x) ∂ν))) at hx
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at hx
    have hS (f : Fin (Fintype.card (OfferType os))→ℝ) : (∑ i,f (phys i))=∑ j,f j :=
      phys.sum_comp f
    unfold nativeDisabledConnectedAtPrefix nativePhysicalHalfBraceAtPrefix nativeDisabledFirstMeanAtPrefix
    dsimp only
    rw [ite_eq_left hG,ite_eq_left hG,ite_eq_left hG,ite_eq_left hG]
    simp only [Function.comp_apply,nativeNeutralHorizons,nativeNeutralRootPerm_zero,
      nativeNeutralRootPerm_one,nativeNeutralRootPerm_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two]
    let A (i : Fin (Fintype.card (OfferType os))) : ℝ :=
      ∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape phys.symm x) ∂ν
    let B (i : Fin (Fintype.card (OfferType os))) : ℝ :=
      ∫ x,activePassiveBrace i (F 1) (F 2) Z (braceTape phys.symm x) ∂ν
    change rootTripleConnected clockMeasure (F 0) (F 1) (F 2) =
      (1/2:ℝ)*(∑ p : OfferType os,A (phys p))+
      rootMean clockMeasure (F 0)*((1/2:ℝ)*(∑ p : OfferType os,B (phys p)))
    rw [hS A,hS B]
    exact hx.trans (by dsimp only [A,B]; ring)
  · simp [nativeDisabledConnectedAtPrefix,nativePhysicalHalfBraceAtPrefix,
      nativeDisabledFirstMeanAtPrefix,g,G,hG]

def nativeEffectiveConnectedAtPrefix (n : ℕ) (T : Offer)
    (root : Fin 3→{e // e∈faceEdges T}) (hi : Function.Injective root)
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let R := nativeOwnedCoreRoster n (nativeTerminalDepth n)
  (∑ C∈R,nativeEffectiveHalfBraceAtPrefix n T root hi t h C)+
    nativeDisabledFirstMeanAtPrefix n T root t h*
      (∑ C∈R,nativeEffectiveHalfBraceAtPrefix n T (root∘nativeNeutralRootPerm)
        (hi.comp nativeNeutralRootPerm.injective) (nativeNeutralHorizons t) h C)

set_option maxHeartbeats 16000000 in
theorem eventually_native_connected_to_effective_source (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (root : ∀ T : Offer,Fin 3→{e // e∈faceEdges T})
      (hRoot : ∀ T,Function.Injective (root T)) (t : Offer→Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∀ T i,t T i≤1) →
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
          |nativeDisabledConnectedAtPrefix n T (root T) (t T) h-
            nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T) h|)≤
        2*(22*(n:ℝ)^(3/4:ℝ)+(n:ℝ)^(-13:ℝ)+
           (n:ℝ)^3*((59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W))) := by
  classical
  filter_upwards [eventually_native_physical_to_effective_half_brace W] with n hBase
  intro root hRoot t Q ht
  let C := 22*(n:ℝ)^(3/4:ℝ)+(n:ℝ)^(-13:ℝ)+
    (n:ℝ)^3*((59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W))
  let root' (T : Offer) := root T∘nativeNeutralRootPerm
  let hRoot' (T : Offer) := (hRoot T).comp nativeNeutralRootPerm.injective
  let t' (T : Offer) := nativeNeutralHorizons (t T)
  have ht' (T : Offer) (i : Fin 3) : t' T i≤1 := by
    fin_cases i <;> simp [t',nativeNeutralHorizons,ht]
  let R := nativeOwnedCoreRoster n (nativeTerminalDepth n)
  let D (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativePhysicalHalfBraceAtPrefix n T (root T) (t T) h-
      ∑ j∈R,nativeEffectiveHalfBraceAtPrefix n T (root T) (hRoot T) (t T) h j
  let D' (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativePhysicalHalfBraceAtPrefix n T (root' T) (t' T) h-
      ∑ j∈R,nativeEffectiveHalfBraceAtPrefix n T (root' T) (hRoot' T) (t' T) h j
  have hPoint (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
      |nativeDisabledConnectedAtPrefix n T (root T) (t T) h-
        nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T) h|≤|D T h|+|D' T h| := by
    rw [native_connected_is_two_original_half_braces]
    unfold nativeEffectiveConnectedAtPrefix
    let c := nativeDisabledFirstMeanAtPrefix n T (root T) (t T) h
    calc
      _=|D T h+c*D' T h| := by unfold D D' c root' t' R; congr 1; ring
      _ ≤ |D T h| + |c| * |D' T h| := by rw [←abs_mul]; apply abs_add_le
      _≤|D T h|+|D' T h| :=
        add_le_add_right ((mul_le_mul_of_nonneg_right (native_disabled_first_mean_abs_le n T (root T) (t T) h)
          (abs_nonneg _)).trans_eq (one_mul _)) _
  calc
    _≤∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*(|D T h|+|D' T h|) :=
      Finset.sum_le_sum (fun T _=>Finset.sum_le_sum
        (fun h hh=>mul_le_mul_of_nonneg_left (hPoint T h) (Q.weight_nonneg h hh)))
    _≤C+C := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact add_le_add (hBase root hRoot t ht) (hBase root' hRoot' t' ht')
    _=_ := by unfold C; ring

end
end JSP960.TrueFourCycle
