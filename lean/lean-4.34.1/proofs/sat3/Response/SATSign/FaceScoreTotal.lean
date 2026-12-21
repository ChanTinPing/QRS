module

public import Response.SATSign.FaceScoreCell
@[expose] public section

namespace Response.SATSign
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gridTotal (J : ι → ι → ℤ) (n W l u : ι → ℤ) (E Z P Q b η : ℤ) : ℤ :=
  ∑ i,gridScoreCell E Z P Q b η (n i) (W i) ((l+u) i) ((u-l) i)
    (intReply J (l+u) i) (intReply (fun i j=>|J i j|) (u-l) i)

omit [DecidableEq ι] in
theorem intReply_toReal (J : ι → ι → ℤ) (x : ι → ℤ) (i : ι)
    {E P Z η : ℤ} (hE : 0<E) (hP : 0<P) (hZ : 0<Z) :
    rowResponse (realFaceMatrix E Z η J) (boxToReal P x) i =
          ((η:ℝ)/((E:ℝ)*Z*P))*(intReply J x i:ℝ) := by
  unfold rowResponse intReply
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold realFaceMatrix boxToReal
  push_cast
  have hEr : (E:ℝ)≠0 := by positivity
  have hPr : (P:ℝ)≠0 := by positivity
  have hZr : (Z:ℝ)≠0 := by positivity
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem abs_realFaceMatrix {E Z η : ℤ} (J : ι → ι → ℤ)
    (hE : 0<E) (hZ : 0<Z) (hη : 0≤η) :
    (fun i j=>|realFaceMatrix E Z η J i j|)=
      realFaceMatrix E Z η (fun i j=>|J i j|) := by
  ext i j : 2
  unfold realFaceMatrix
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(η:ℝ)/E), abs_div,
    abs_of_nonneg (by positivity : (0:ℝ)≤(Z:ℝ)),Int.cast_abs]

omit [DecidableEq ι] in
/-- The reported final signed integer score dominates the exact real score
everywhere in the checked box, not only at the computed centre. -/
theorem gridTotal_sound (J : ι → ι → ℤ) (hJ : ∀ i j,J i j=J j i)
    (n W l u : ι → ℤ) {E Z X P Q b η : ℤ} {x : ι → ℝ}
    (hE : 0<E) (hZ : 0<Z) (hX : 0<X) (hP : P=2*X) (hQ : 0<Q)
    (hPQ : P*Q=E^2) (hb : 0≤b) (hb' : 2*b<E) (hη : 0≤η)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i) (hl : ∀ i,0≤l i)
    (hlu : ∀ i,l i≤u i) (hx : x∈realBox (boxToReal X l) (boxToReal X u))
    (h₂ : (E^2/2)*2=E^2)
    (hA : (E^4/(E*Z*P))*(E*Z*P)=E^4) (hB : (E^4/(E*Z*P^2))*(E*Z*P^2)=E^4) :
    let A := realFaceMatrix E Z η J
    let L := weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ))
    (E:ℝ)^4*faceScore A L x ≤ (gridTotal J n W l u E Z P Q b η:ℝ) := by
  let A := realFaceMatrix E Z η J
  let L := weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ))
  let D := weightedLossD ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ))
  let c := boxToReal P (l+u)
  let r := boxToReal P (u-l)
  let v := x-c
  have hPs : 0<P := by omega
  have hbR' : (b:ℝ)/E<1/2 := (div_lt_iff₀ (by positivity : 0<(E:ℝ))).2 (by
    have hh : 2*(b:ℝ)<(E:ℝ) := by exact_mod_cast hb'
    linarith)
  have hcv : c+v=x := by unfold v; abel
  have hs (i : ι) : c i-r i=boxToReal X l i ∧ c i+r i=boxToReal X u i := by
    have hXr : (X:ℝ)≠0 := by positivity
    unfold c r boxToReal
    rw [hP]
    simp only [Pi.add_apply,Pi.sub_apply,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub]
    constructor <;> field_simp <;> ring
  have hv (i : ι) : |v i|≤r i := by
    obtain ⟨ha,hb⟩ := (mem_realBox.mp hx i)
    rw [← (hs i).1] at ha
    rw [← (hs i).2] at hb
    apply abs_le.mpr
    change -r i≤x i-c i ∧ x i-c i≤r i
    constructor <;> linarith
  have hC (i : ι) : 0≤c i := by
    unfold c boxToReal
    have hz := (hl i).trans (hlu i)
    have h := add_nonneg (hl i) hz
    simp only [Pi.add_apply]
    positivity
  have hXnn (i : ι) : 0≤(c+v) i := by
    rw [hcv]
    have hh := (mem_realBox.mp hx i).1
    have h : 0≤boxToReal X l i := by unfold boxToReal; have := hl i; positivity
    exact h.trans hh
  have H := faceLoss_center_bound A (fun i j=>by unfold A realFaceMatrix; rw [hJ i j])
    ((b:ℝ)/E) (boxToReal E n) (fun i : ι=>(W i:ℝ)) c r v (by positivity) hbR'
    (fun i=>by unfold boxToReal; have := hn i; positivity)
    (fun i=>by exact_mod_cast hW i) hC hXnn hv
  rw [hcv] at H
  change faceScore A L x ≤ faceScore A L c+bilinearRows (fun i j=>|A i j|) r r+
      (∑ i,|2*rowResponse A c i-D i (c i)| * r i) at H
  have Heq :
      faceScore A L c+bilinearRows (fun i j=>|A i j|) r r+(∑ i,|2*rowResponse A c i-D i (c i)| * r i) =
        ∑ i,(rowResponse A c i*c i+rowResponse (fun i j=>|A i j|) r i*r i-L i (c i)+
          |2*rowResponse A c i-D i (c i)| * r i) := by
    unfold faceScore
    rw [bilinearRows_cross A c c,bilinearRows_cross _ r r]
    simp only [sum_add_distrib,sum_sub_distrib]
    abel
  rw [Heq] at H
  apply (mul_le_mul_of_nonneg_left H (show 0≤(E:ℝ)^4 by positivity)).trans
  unfold gridTotal
  rw [mul_sum,Int.cast_sum]
  apply sum_le_sum
  intro i _
  have hi := gridScoreCell_sound (p:=(l+u) i) (r:=(u-l) i) (a:=intReply J (l+u) i)
    (d:=intReply (fun i j=>|J i j|) (u-l) i) (η:=η) hE hZ hPs hQ hPQ hb hb' (hn i) (hW i)
    (add_nonneg (hl i) ((hl i).trans (hlu i))) (sub_nonneg.mpr (hlu i)) h₂ hA hB
  unfold A c r L D
  rw [abs_realFaceMatrix J hE hZ hη,intReply_toReal J (l+u) i hE hPs hZ,
    intReply_toReal (fun i j=>|J i j|) (u-l) i hE hPs hZ]
  exact hi

end Response.SATSign
