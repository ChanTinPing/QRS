module

public import Response.SATSign.FaceLoss
@[expose] public section

namespace Response.SATSign
open Set Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fix exactly one coordinate. Although the other coordinates change the
linear and constant terms of its score, they never enter the curvature. -/
theorem faceLoss_slice_semiconvex (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (b : ℝ) (n W x : ι → ℝ) (i : ι) (hW : W i=2)
    {a z C : ℝ} (ha : 0≤a) (hn : 0<n i)
    (hb : ∀ y∈Icc a z,
      (2-3*b-b*(n i/Real.sqrt ((n i)^2+y))^2)/(8*Real.sqrt ((n i)^2+y))≤2*A i i+C) :
    ConvexOn ℝ (Icc a z)
      (fun y => oneCoordinate (faceScore A (weightedLoss b n W)) x i y+C*y^2/2) := by
  let B := 2*rowResponse A x i - 2*A i i*x i
  let E := bilinearRows A x x-2*x i*rowResponse A x i+A i i*(x i)^2 -
    (∑ j, weightedLoss b n W j (x j)) + weightedLoss b n W i (x i)
  convert quad_loss_semiconvex (b:=b) (n:=n i) (A:=A i i) (B:=B) (D:=E) ha hn hb using 1
  funext t
  simp only [oneCoordinate,faceScore,bilinearRows_update A hs,penalty_update]
  have h : weightedLoss b n W i t = loss b (n i) t/2 := by simp [weightedLoss,hW]
  rw [h]
  dsimp [B,E]
  ring

/-- Low bridge: the upper face alone pays for the fixed-coordinate
interpolation loss. No putative optimizer at the other face enters. -/
theorem faceLoss_low_bridge (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (b η : ℝ) (n W x : ι → ℝ) (i : ι) {a z : ℝ} (ha : 0≤a)
    (hW : W i=2) (hx : x i∈Icc a z)
    (hb : 0.375≤b) (hn : 0.267≤n i) (hA : 0.09≤2*A i i)
    (hη : 0.83≤η) (hw : z-a≤0.0084)
    (hm : ∀ t∈Icc a z, 0.370≤Real.sqrt ((n i)^2+t) ∧ Real.sqrt ((n i)^2+t)≤0.384)
    (hlo : oneCoordinate (faceScore A (weightedLoss b n W)) x i a≤0)
    (hhi : oneCoordinate (faceScore A (weightedLoss b n W)) x i z≤-0.0000081*η) :
    faceScore A (weightedLoss b n W) x≤0 := by
  have hwidth : 0≤z-a := sub_nonneg.mpr (hx.1.trans hx.2)
  have H := faceLoss_slice_semiconvex A hs b n W x i hW ha (by linarith : 0<n i)
    (C:=0.15) (fun t ht => low_face_curvature hb hn (hm t ht).1 (hm t ht).2 hA)
  have F := face_interval hx (by norm_num : (0:ℝ)≤0.15) H
    (Or.inr ⟨hlo,by linarith only [hhi,low_face_allowance hwidth hw hη]⟩)
  simpa [oneCoordinate,Function.update_eq_self] using F

/-- Mixed bridge: the lower face pays all curvature allowance and the
strict bound of the upper face is preserved. -/
theorem faceLoss_mixed_bridge (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (b η : ℝ) (n W x : ι → ℝ) (i : ι) {a z : ℝ} (ha : 0≤a)
    (hn : 0<n i) (hW : W i=2) (hx : x i∈Icc a z)
    (hb : 0.36≤b) (hA : 0≤A i i) (hw : z-a≤0.0079)
    (hm : ∀ t∈Icc a z, 0.38≤Real.sqrt ((n i)^2+t))
    (hlo : oneCoordinate (faceScore A (weightedLoss b n W)) x i a+0.0000081*η < -0.000020)
    (hhi : oneCoordinate (faceScore A (weightedLoss b n W)) x i z+0.0000081*η < -0.000001) :
    faceScore A (weightedLoss b n W) x+0.0000081*η < -0.000001 := by
  let f := oneCoordinate (faceScore A (weightedLoss b n W)) x i
  let C : ℝ := 0.31*(z-a)^2/2
  let B := max (f a+C) (f z)
  have hwidth : 0≤z-a := sub_nonneg.mpr (hx.1.trans hx.2)
  have H := faceLoss_slice_semiconvex A hs b n W x i hW ha hn (C:=0.31)
    (fun t ht => bridge_face_curvature hb (hm t ht) (by positivity))
  have hB : B+0.0000081*η < -0.000001 := by
    unfold B
    rw [← max_add_add_right]
    apply max_lt
    · change oneCoordinate (faceScore A (weightedLoss b n W)) x i a+0.31*(z-a)^2/2+0.0000081*η < -0.000001
      linarith only [hlo,bridge_face_allowance hwidth hw]
    · exact hhi
  have F := face_interval hx (by norm_num : (0:ℝ)≤0.31) H
    (b:=B) (Or.inl ⟨by
      change f a≤B-C
      exact (le_sub_iff_add_le).mpr (le_max_left (f a+C) (f z)),
      le_max_right (f a+C) (f z)⟩)
  simp only [oneCoordinate,Function.update_eq_self] at F
  linarith only [F,hB]

end Response.SATSign
