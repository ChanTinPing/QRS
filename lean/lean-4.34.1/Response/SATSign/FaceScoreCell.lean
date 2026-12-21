module

public import Response.SATSign.FaceScoreGrid
@[expose] public section

namespace Response.SATSign
open Set Finset

@[simp] theorem faceAbs_eq (x : ℤ) : faceAbs x = |x| := by
  unfold faceAbs
  exact abs_eq_max_neg.symm


/-- Exact directed upper price for one coordinate, with the original units
and scale factors of the reference integer certificate. -/
theorem gridScoreCell_sound {E Z P Q b η n W p r a d : ℤ}
    (hE : 0<E) (hZ : 0<Z) (hP : 0<P) (hQ : 0<Q) (hPQ : P*Q=E^2)
    (hb : 0≤b) (hb' : 2*b<E) (hn : 0<n) (hW : 0<W)
    (hp : 0≤p) (hr : 0≤r) (h₂ : (E^2/2)*2=E^2)
    (hG : (E^4/(E*Z*P))*(E*Z*P)=E^4) (hC : (E^4/(E*Z*P^2))*(E*Z*P^2)=E^4) :
    let y := (p:ℝ)/P
    let w := (r:ℝ)/P
    let A := ((η:ℝ)/(E*Z*P))*(a:ℝ)
    let B := ((η:ℝ)/(E*Z*P))*(d:ℝ)
    let L := weightedLoss ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
    let D := weightedLossD ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
    (E:ℝ)^4*(A*y+B*w-L y+|2*A-D y| * w)≤(gridScoreCell E Z P Q b η n W p r a d : ℝ) := by
  let y := (p:ℝ)/P
  let w := (r:ℝ)/P
  let A := ((η:ℝ)/(E*Z*P))*(a:ℝ)
  let B := ((η:ℝ)/(E*Z*P))*(d:ℝ)
  let L := weightedLoss ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
  let D := weightedLossD ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
  let m := gridCenterRoot n p Q
  let G := 2*η*a*(E^4/(E*Z*P))
  let g := max |G-gridSlopeFloor E b n W m| |G-gridSlopeFloor E b n W (m+1)-1|
  have hgi : ((E^4/(E*Z*P):ℤ):ℝ)=(E:ℝ)^4/((E:ℝ)*Z*P) := by
    refine (eq_div_iff (by positivity : (E:ℝ)*Z*P≠0)).2 ?_
    exact_mod_cast hG
  have hci : ((E^4/(E*Z*P^2):ℤ):ℝ)=(E:ℝ)^4/((E:ℝ)*Z*P^2) := by
    refine (eq_div_iff (by positivity : (E:ℝ)*Z*P^2≠0)).2 ?_
    exact_mod_cast hC
  have hGa : (G:ℝ)=(E:ℝ)^4*(2*A) := by
    unfold G A
    push_cast
    rw [hgi]
    ring
  have hCq : (E:ℝ)^4*(A*y+B*w)=((η*(a*p+d*r)*(E^4/(E*Z*P^2)):ℤ):ℝ) := by
    unfold A B y w
    push_cast
    rw [hci]
    have hE' : (E:ℝ)≠0 := by positivity
    have hP' : (P:ℝ)≠0 := by positivity
    have hZ' : (Z:ℝ)≠0 := by positivity
    field_simp
    <;> ring
  obtain ⟨hL,hLo,hHi⟩ := gridCenter_eval hE hP hQ hPQ hb hb' hn hW hp h₂
  have hc₁ := grad_interval_bound hLo hHi (G:=(G:ℤ))
  have habs : (E:ℝ)^4*|2*A-D y|≤(g:ℝ) := by
    unfold g
    push_cast
    rw [← sub_add_eq_sub_sub]
    have hval : (G:ℝ)-(E:ℝ)^4*D y=(E:ℝ)^4*(2*A-D y) := by rw [hGa]; ring
    rw [hval,abs_mul,abs_of_nonneg (by positivity : 0≤(E:ℝ)^4)] at hc₁
    exact hc₁
  have hc₂ := mul_le_mul_of_nonneg_right habs (show 0≤w by unfold w; positivity)
  have hc₃ : (g:ℝ)*w ≤ (ceilDiv (g*r) P : ℝ) := by
    unfold w
    have h := div_le_ceil (g*r) hP
    push_cast at h
    simpa [mul_div_assoc] using h
  change (E:ℝ)^4*(A*y+B*w-L y+|2*A-D y| * w) ≤ (gridScoreCell E Z P Q b η n W p r a d : ℝ)
  unfold gridScoreCell
  simp only [faceAbs_eq]
  change _ ≤ ((η*(a*p+d*r)*(E^4/(E*Z*P^2))-gridLossFloor E b n W m+ceilDiv (g*r) P:ℤ):ℝ)
  push_cast at hCq ⊢
  change (gridLossFloor E b n W m : ℝ)≤(E:ℝ)^4*L y at hL
  linarith only [hCq,hL,hc₂.trans hc₃,
    show (E:ℝ)^4*(A*y+B*w-L y+|2*A-D y| * w)=(E:ℝ)^4*(A*y+B*w)-(E:ℝ)^4*L y+((E:ℝ)^4*|2*A-D y|)*w by ring]

end Response.SATSign
