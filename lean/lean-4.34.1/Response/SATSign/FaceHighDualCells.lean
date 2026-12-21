module

public import Response.SATSign.FaceHighDualInt
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

/-- Every checked cell uses one common price throughout, and the flag is a
function of the prior survival value. Cells can overlap. The first
valid type-I cell takes priority; if none exists, a type-II cell is used. -/
theorem actualPrice_cells {ι κ η : Type*} (I : Finset ι) (J : Finset κ) (E : Finset η)
    (g : ι→ℝ) (n t : ι→ℕ) (w : κ→ℝ) (d : κ→ℕ)
    (x y L U : η→ℝ) (primary : η→Bool)
    {R ε : ℝ} (hR : 0≤R)
    (hCover : ∀ z∈Ico (0:ℝ) 1,∃ e∈E,z∈Icc (x e) (y e))
    (hEdges : ∀ e∈E,0≤x e ∧ x e≤y e ∧ y e≤1)
    (hCap : ∀ e∈E,max (L e-highPoly J w d (x e)) (U e-highPoly J w d (y e))+
      (y e-x e)^2/8*highCurvature J w d (y e) ≤ ε)
    (hFirst : ∀ e∈E,primary e=true→
      y e<1 ∧
      (∀ v∈Icc (0:ℝ) 1,highMesh (highPressure R (x e)) (fun i=>max (g i) 0*(x e)^t i) n I v≤L e) ∧
      (∀ v∈Icc (0:ℝ) 1,highMesh (highPressure R (y e)) (fun i=>max (g i) 0*(y e)^t i) n I v≤U e))
    (hSecond : ∀ e∈E,primary e=false→
      R/(1+Real.sqrt (1-x e))+highPoly I (fun i=>max (g i) 0) t (x e)≤L e ∧
      R/(1+Real.sqrt (1-y e))+highPoly I (fun i=>max (g i) 0) t (y e)≤U e)
    {prior : Law} {P : ChannelLaw} (hCal : Calibrated prior P)
    (hI : Integrable invValue prior.toMeasure) (hA : ∀ᵐ a ∂prior.toMeasure,0<a.val) :
    (∫ u,actualPriceRaw I g n t R u ∂P.toMeasure)≤
      ∫ a:UnitInterval,(1-a.val)*(highPoly J w d (1-a.val)+ε) ∂prior.toMeasure := by
  classical
  let Z (a : UnitInterval) := 1-a.val
  let S : Set UnitInterval := ⋃ e∈E.filter (fun e=>primary e=true),Z ⁻¹' Icc (x e) (y e)
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hS : MeasurableSet S := by
    unfold S
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun e _=> hZ.measurable measurableSet_Icc
  have hMem (a : UnitInterval) : a∈S ↔ ∃ e∈E,primary e=true ∧ Z a∈Icc (x e) (y e) := by
    unfold S
    simp only [mem_iUnion,Set.mem_preimage,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hs⟩,ha⟩
      exact ⟨e,he,hs,ha⟩
    · rintro ⟨e,he,hs,ha⟩
      exact ⟨e,⟨he,hs⟩,ha⟩
  have hV : Continuous (fun a=>highPoly J w d (Z a)+ε) := by
    unfold highPoly
    exact (continuous_finsetSum _ fun i _=>continuous_const.mul (hZ.pow _)).add continuous_const
  have H := actualPrice_signed_bound I g n t hR hCal hI hA S hS
      (fun a=>highPoly J w d (Z a)+ε) hV
  apply H
  · intro a ha _ v hv
    obtain ⟨e,he,hs,hC⟩ := (hMem a).1 ha
    obtain ⟨hl,hm,_⟩ := hEdges e he
    obtain ⟨hr,h1,h2⟩ := hFirst e he hs
    have B := (highOuter_first I J g n t w d hR hl hm hr hC h1 h2 hv).trans (hCap e he)
    dsimp only [Z] at B ⊢
    linarith only [B]
  · intro a ha haPos
    have hZa : Z a∈Ico (0:ℝ) 1 := ⟨sub_nonneg.2 a.property.2,by dsimp [Z]; linarith⟩
    obtain ⟨e,he,hC⟩ := hCover _ hZa
    have hs : primary e=false := by
      cases hp : primary e
      · rfl
      · exact (ha ((hMem a).2 ⟨e,he,hp,hC⟩)).elim
    obtain ⟨hl,hm,hr⟩ := hEdges e he
    obtain ⟨h1,h2⟩ := hSecond e he hs
    have B := (highOuter_second I J g t w d hR hl hm hr hC h1 h2).trans (hCap e he)
    have heq : 1-Z a=a.val := by unfold Z; ring
    rw [heq] at B
    unfold highPoly at B ⊢
    dsimp only [Z] at B ⊢
    linarith only [B]

#print axioms actualPrice_cells

end Response.SATSign
