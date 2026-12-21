module

public import Response.ERLower.QRSColourCompactMarked
@[expose] public section

open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T] {k : ℕ}

private theorem axis_base_pos (hk : 2≤k) {p q : ℝ}
    (_hp : 0≤p) (hp' : p≤1/k) (hq : 0≤q) (hq' : q≤1/k) :
    0<base k p q := by
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hK : 0<(k:ℝ) := by linarith
  have h : (k:ℝ)*p*q≤k*(1/k)*(1/k) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp' hK.le) hq' hq
      (mul_nonneg hK.le (by positivity))
  rw [show (k:ℝ)*(1/k)*(1/k)=1/k by field_simp] at h
  exact sub_pos.mpr (h.trans_lt ((div_lt_iff₀ hK).mpr (by linarith)))

def freshRatioC (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (q : ℝ) (R : Fin k → ℝ) (hq : 0≤q) (hq' : q≤1/k) : C(T,ℝ) where
  toFun x := edgeRatio k (scaledPrior (1/k) u x) q (P.letter x).p R
  continuous_toFun := by
    unfold edgeRatio dot base
    exact (continuous_const.sub (continuous_finsetSum _
      (fun a _ => (P.P a).continuous.mul continuous_const))).div
      (continuous_const.sub ((continuous_const.mul (scaledPrior (1/k) u).continuous).mul continuous_const))
      (fun x => (axis_base_pos hk (scaled_prior_mem _ (by positivity) u x).1
        (scaled_prior_mem _ (by positivity) u x).2 hq hq').ne')

def freshEntropyC (B : C(T,ℝ)) : C(T,ℝ) :=
  ⟨fun x => entropyMass (B x),Real.continuous_mul_log.comp B.continuous⟩

def portProductC (L : ℝ) (B : C(T,ℝ)) : C(T,ℝ) :=
  ⟨fun x => entropyMass (L*B x),Real.continuous_mul_log.comp (continuous_const.mul B.continuous)⟩

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
theorem compact_fresh_calibrated (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (q : ℝ) (R : Fin k → ℝ) (hq : 0≤q) (hq' : q≤1/k)
    (δ : C(T,ℝ) →L[ℝ] ℝ) (hc : CompactBalance u P.P δ) :
    δ (freshRatioC hk P u q R hq hq')=0 := by
  let f : C(UnitInterval,ℝ) :=
    ⟨fun z => (base k ((1/k)*(z:ℝ)) q)⁻¹,by
      unfold base
      exact (continuous_const.sub ((continuous_const.mul
        (continuous_const.mul continuous_subtypeVal)).mul continuous_const)).inv₀
        (fun z => (axis_base_pos hk (mul_nonneg (by positivity) z.property.1)
          (mul_le_of_le_one_right (by positivity) z.property.2) hq hq').ne')⟩
  have he : freshRatioC hk P u q R hq hq' =
      f.comp u-∑ a,R a • ((f.comp u)*P.P a) := by
    ext x
    simp only [freshRatioC,edgeRatio,dot,base,ContinuousMap.coe_mk,_root_.sub_apply,
      FunLike.coe_sum,Finset.sum_apply,_root_.smul_apply,_root_.mul_apply,
      ContinuousMap.comp_apply,smul_eq_mul,ColourFamily.letter,scaledPrior,f,div_eq_mul_inv]
    rw [sub_mul,one_mul,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro a _
    ring
  rw [he]
  simp only [map_sub,map_sum,map_smul,hc.mass,hc.colour,smul_zero,sum_const_zero,sub_zero]

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
theorem compact_signed_insertion (L : ℝ) (B : C(T,ℝ))
    (δ : C(T,ℝ) →L[ℝ] ℝ) (hB : δ B=0) :
    δ (portProductC L B)=L*δ (freshEntropyC B) := by
  have he : portProductC L B = L • freshEntropyC B+(entropyMass L) • B := by
    ext x
    change entropyMass (L*B x)=L*entropyMass (B x)+entropyMass L*B x
    rw [entropy_product]
    ring
  rw [he]
  simp [hB,smul_eq_mul]

def compactOldPrior (hk : 2≤k) (u : C(T,UnitInterval)) {n : ℕ} (y : Fin n → T) :=
  normalizedLetter (oldWord (symmetricFamily hk u).letter y) (some ⟨0,by omega⟩)

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
private theorem compact_old_prior_eq (hk : 2≤k) (u : C(T,UnitInterval))
    {n : ℕ} (y : Fin n → T) (a : Fin k) :
    normalizedLetter (oldWord (symmetricFamily hk u).letter y) (some a)=compactOldPrior hk u y := by
  unfold compactOldPrior
  apply colour_prior_symmetric
  intro p hp a b
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  subst p
  rfl

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
theorem compact_old_prior_bounds (hk : 2≤k) (u : C(T,UnitInterval)) {n : ℕ} (y : Fin n → T) :
    0≤compactOldPrior hk u y ∧ compactOldPrior hk u y≤1/k := by
  constructor
  · exact normalized_letter_nn _ _
  · have ht := normalized_sum_le (oldWord (symmetricFamily hk u).letter y)
    rw [Fintype.sum_option] at ht
    simp_rw [compact_old_prior_eq hk u y,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    apply (le_div_iff₀ hK).mpr
    have h0 := normalized_letter_nn (oldWord (symmetricFamily hk u).letter y) none
    linarith

def compactOldRatio (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    {n : ℕ} (y : Fin n → T) :=
  Channel.Z (oldWord P.letter y)/Channel.Z (oldWord (symmetricFamily hk u).letter y)

def compactOldEntropy (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    {n : ℕ} (y : Fin n → T) : C(T,ℝ) :=
  freshEntropyC (freshRatioC hk P u (compactOldPrior hk u y)
    (fun a => normalizedLetter (oldWord P.letter y) (some a))
    (compact_old_prior_bounds hk u y).1 (compact_old_prior_bounds hk u y).2)

theorem real_compact_port_response (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (hc : CompactBalance u P.P (reportDifference ν μ))
    {n : ℕ} (y : Fin n → T) :
    (∫ x,addedPortRead hk P u x y ∂ν.toMeasure)-(∫ x,addedPortRead hk P u x y ∂μ.toMeasure) =
      compactOldRatio hk P u y * reportDifference ν μ (compactOldEntropy hk P u y) := by
  let q := compactOldPrior hk u y
  let R := fun a : Fin k => normalizedLetter (oldWord P.letter y) (some a)
  let L := compactOldRatio hk P u y
  let B := freshRatioC hk P u q R (compact_old_prior_bounds hk u y).1
    (compact_old_prior_bounds hk u y).2
  have he (x : T) : addedPortRead hk P u x y=portProductC L B x := by
    have h := actual_colour_likelihood (P.letter x) ((symmetricFamily hk u).letter x)
       (fun i => P.letter (y i)) (fun i => (symmetricFamily hk u).letter (y i)) q
       (scaledPrior (1/k) u x) (fun _ => rfl) (compact_old_prior_eq hk u y)
    change Channel.Z (P.letter x::oldWord P.letter y)/
        Channel.Z ((symmetricFamily hk u).letter x::oldWord (symmetricFamily hk u).letter y) = L*B x at h
    exact congrArg entropyMass h
  simp_rw [he]
  change reportDifference ν μ (portProductC L B) = L*reportDifference ν μ (freshEntropyC B)
  exact compact_signed_insertion L B (reportDifference ν μ)
    (compact_fresh_calibrated hk P u q R _ _ _ hc)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.real_compact_port_response