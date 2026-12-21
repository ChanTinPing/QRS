module

public import Response.SATSign.FaceQuadratic
public import Response.SATSign.FiniteResponse
@[expose] public section

namespace Response.SATSign
open Set Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loss_deriv_strictMono {b n l u : ℝ} (hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hl : 0≤l) :
    StrictMonoOn (deriv (loss b n)) (Icc l u) := by
  have hdom (x : ℝ) (hx : x∈Icc l u) : 0<n^2+x := add_pos_of_pos_of_nonneg (by positivity) (hl.trans hx.1)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (loss_deriv2 (hdom x hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(loss_deriv2 (hdom x hx')).deriv]
    have hm : n≤Real.sqrt (n^2+x) :=
      (Real.le_sqrt hn.le (add_nonneg (sq_nonneg _) (hl.trans hx'.1))).mpr (by linarith only [hl.trans hx'.1])
    have hm0 : 0<Real.sqrt (n^2+x) := Real.sqrt_pos.2 (hdom x hx')
    have hq : (n/Real.sqrt (n^2+x))^2≤1 := by
      have hh := pow_le_pow_left₀ (div_nonneg hn.le hm0.le) ((div_le_one hm0).2 hm) 2
      linarith
    have hp := mul_le_mul_of_nonneg_left hq hb
    apply div_pos _ (by positivity)
    linarith only [hp,hb']

theorem loss_eq_price {b n w : ℝ} (hn : 0<n) (hw : 0≤w) :
    loss b n w = lossPrice b n (Real.sqrt (n^2+w))*w^2 := by
  let m := Real.sqrt (n^2+w)
  have hm0 : 0≤m := Real.sqrt_nonneg _
  have hm : (m+n)≠0 := by positivity
  have hm' : m^2=n^2+w := Real.sq_sqrt (by positivity)
  have he : w=(m-n)*(m+n) := by nlinarith only [hm']
  unfold loss lossPrice
  dsimp only
  change ((2/3-b)*m+(1/3-b)*n)*(m-n)^2 =
     ((2/3-b)*m+(1/3-b)*n)/(m+n)^2*w^2
  rw [he]
  field_simp [hm]

theorem loss_price_cap {b n w u p : ℝ} (hn : 0<n) (hw : 0≤w) (hu : w≤u)
    (hp : p ≤ min (lossPrice b n n) (lossPrice b n (Real.sqrt (n^2+u)))) :
    p*w^2 ≤ loss b n w := by
  rw [loss_eq_price hn hw]
  refine mul_le_mul_of_nonneg_right (hp.trans (lossPrice_endpoint_min hn.le (by positivity) ?_ ?_)) (sq_nonneg _)
  · exact (Real.le_sqrt hn.le (by positivity)).mpr (by linarith)
  · exact Real.sqrt_le_sqrt (add_le_add_right hu _)

noncomputable def weightedLoss (b : ℝ) (n W : ι → ℝ) (i : ι) (y : ℝ) : ℝ :=
  loss b (n i) y / W i

noncomputable def weightedLossD (b : ℝ) (n W : ι → ℝ) (i : ι) (y : ℝ) : ℝ :=
  deriv (loss b (n i)) y / W i

omit [Fintype ι] [DecidableEq ι] in
theorem weightedLoss_slope (b : ℝ) (n W : ι → ℝ) (i : ι) {y : ℝ}
    (h : 0<(n i)^2+y) :
    HasDerivAt (weightedLoss b n W i) (weightedLossD b n W i y) y := by
  have hD := loss_deriv (b:=b) h
  unfold weightedLossD
  rw [hD.deriv]
  exact hD.div_const (W i)

omit [Fintype ι] [DecidableEq ι] in
theorem weightedLoss_strictMono (b : ℝ) (hb : 0≤b) (hb' : b<1/2)
    (n W l u : ι → ℝ) (i : ι) (hn : 0<n i) (hW : 0<W i) (hl : 0≤l i) :
    StrictMonoOn (weightedLossD b n W i) (Icc (l i) (u i)) :=
  fun _ hx _ hy hxy => div_lt_div_of_pos_right (loss_deriv_strictMono hb hb' hn hl hx hy hxy) hW

/-- If the integer upper- and lower-face tests are validated, the computed
tightening preserves the original maximizer of the genuine loss function. -/
theorem lossBox_tighten (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (b : ℝ) (n W : ι → ℝ) (hb : 0≤b) (hb' : b<1/2)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i)
    {l u l' u' x : ι → ℝ} (ha : ∀ i,0≤l i)
    (hx : x∈realBox l u) (hm : IsMaxOn (faceScore A (weightedLoss b n W)) (realBox l u) x)
    (hl : ∀ i,l i≤l' i) (hu : ∀ i,u' i≤u i) (hlu : ∀ i,l' i≤u' i)
    (hLo : ∀ i, l i=l' i ∨ weightedLossD b n W i (l' i)≤2*rowLower A l u i)
    (hHi : ∀ i, u i=u' i ∨ 2*rowUpper A l u i≤weightedLossD b n W i (u' i)) :
    x∈realBox l' u' ∧ IsMaxOn (faceScore A (weightedLoss b n W)) (realBox l' u') x := by
  refine faceScore_tighten A hs _ _ hx hm hl hu hlu
    (fun i => weightedLoss_slope _ _ _ i ?_)
    (fun i => weightedLoss_strictMono b hb hb' n W l u i (hn i) (hW i) (ha i)) hLo hHi
  exact add_pos_of_pos_of_nonneg (by have := hn i; positivity) ((ha i).trans ((mem_realBox.mp hx i).1))

omit [DecidableEq ι] in
/-- Weighted witness for unequal coordinate prices, with no signed
cancellations discarded until the preceding matrix construction. -/
theorem priced_schur (A : ι → ι → ℝ) (p d x : ι → ℝ) (q : ℝ)
    (hp : ∀ i,0<p i) (hd : ∀ i,0<d i) (hA : ∀ i j,0≤A i j)
    (hs : ∀ i j,A i j=A j i)
    (hR : ∀ i,rowResponse A d i≤q*p i*d i) :
    bilinearRows A x x ≤ q*∑ i,p i*(x i)^2 := by
  let r := fun i => Real.sqrt (p i)
  let B := fun i j => A i j/(r i*r j)
  let w := fun i => d i*r i
  let y := fun i => x i*r i
  have hr0 (i) : 0<r i := Real.sqrt_pos.mpr (hp i)
  have hr (i) : (r i)^2=p i := Real.sq_sqrt (hp i).le
  have hB : ∀ i j,0≤B i j := fun i j =>
    div_nonneg (hA i j) (mul_nonneg (hr0 i).le (hr0 j).le)
  have hS (i j) : B i j=B j i := by simp [B,hs i j,mul_comm]
  have H (i) : (∑ j,B i j*w j) ≤ q*w i := by
    have he : (∑ j,B i j*w j)=(rowResponse A d i)/(r i) := by
      unfold rowResponse
      rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro j _
      dsimp [B,w]
      field_simp [(hr0 i).ne',(hr0 j).ne']
    rw [he]
    apply (div_le_iff₀ (hr0 i)).mpr
    convert hR i using 1
    unfold w
    rw [show q*(d i*r i)*r i = q*(r i)^2*d i by ring,hr]
  have h := weighted_schur B w y q (fun i => mul_pos (hd i) (hr0 i)) hB hS H
  have hL : (∑ i,∑ j, B i j*y i*y j) = bilinearRows A x x := by
    unfold bilinearRows
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [B,y]
    field_simp [(hr0 i).ne',(hr0 j).ne']
  have hR' : (∑ i,(y i)^2)=∑ i,p i*(x i)^2 := by
    apply sum_congr rfl
    intro i _
    rw [show (y i)^2=(r i)^2*(x i)^2 from by unfold y; ring,hr]
  rwa [hL,hR'] at h

omit [DecidableEq ι] in
/-- The homogeneous Schur test of the contracted lower box. The endpoint
price suffices for all points in the box, even under the square root. -/
theorem lossBox_homogeneous (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (hA : ∀ i j,0≤A i j) (b : ℝ) (n W p d u : ι → ℝ) (q : ℝ)
    (hq : q≤1) (hN : ∀ i,0<n i) (hW : ∀ i,0<W i) (hP : ∀ i,0<p i)
    (hd : ∀ i,0<d i) (hR : ∀ i,rowResponse A d i≤q*p i*d i)
    (hE : ∀ i,p i*W i≤min (lossPrice b (n i) (n i))
        (lossPrice b (n i) (Real.sqrt ((n i)^2+u i))))
    {x : ι → ℝ} (hx : x∈realBox (fun _ => 0) u) :
    faceScore A (weightedLoss b n W) x≤0 := by
  have hX := mem_realBox.mp hx
  have hb := priced_schur A p d x q hP hd hA hs hR
  have hS : 0≤(∑ i,p i*(x i)^2) := sum_nonneg (fun i _ => mul_nonneg (hP i).le (sq_nonneg _))
  have hl : (∑ i,p i*(x i)^2) ≤ ∑ i,weightedLoss b n W i (x i) := by
    apply sum_le_sum
    intro i _
    unfold weightedLoss
    apply (le_div_iff₀ (hW i)).mpr
    have hh := loss_price_cap (hN i) (hX i).1 (hX i).2 (hE i)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  have hq' := mul_le_mul_of_nonneg_right hq hS
  unfold faceScore
  linarith only [hb,hl,hq']

omit [DecidableEq ι] in
theorem faceScore_pospart {A : ι → ι → ℝ} (L : ι → ℝ → ℝ) (x : ι → ℝ) (hx : ∀ i,0≤x i) :
    faceScore A L x≤faceScore (fun i j => max (A i j) 0) L x := by
  unfold faceScore bilinearRows
  have h : (∑ i,∑ j,A i j*x i*x j)≤∑ i,∑ j,max (A i j) 0*x i*x j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx i)) (hx j)
  exact sub_le_sub_right h _

/-- Iterating certified tightenings keeps every maximizer. No relation
between different maximizing solutions or asymptotic convergence is used. -/
theorem iterated_lossBox_homogeneous
    (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j)
    (b : ℝ) (n W p d : ι → ℝ) (u : ℕ → ι → ℝ) (N : ℕ) (q : ℝ)
    (hb : 0≤b) (hb' : b<1/2) (hN : ∀ i,0<n i) (hW : ∀ i,0<W i)
    (hq : q≤1) (hP : ∀ i,0<p i) (hd : ∀ i,0<d i)
    (hR : ∀ i,rowResponse A d i≤q*p i*d i)
    (hStep : ∀ k<N, ∀ i,0≤u (k+1) i ∧ u (k+1) i≤u k i ∧
      (u k i=u (k+1) i ∨ 2*rowUpper A (fun _ => 0) (u k) i≤weightedLossD b n W i (u (k+1) i)))
    (h0 : ∀ i,0≤u 0 i)
    (hE : ∀ i,p i*W i≤min (lossPrice b (n i) (n i))
        (lossPrice b (n i) (Real.sqrt ((n i)^2+u N i)))) :
    ∀ x∈realBox (fun _ => 0) (u 0), faceScore A (weightedLoss b n W) x≤0 := by
  let F := faceScore A (weightedLoss b n W)
  have hF : ContinuousOn F (realBox (fun _ => 0) (u 0)) := by
    apply Continuous.continuousOn
    unfold F faceScore bilinearRows weightedLoss loss
    fun_prop
  have hkeep (x : ι → ℝ) (hx : x∈realBox (fun _ => 0) (u 0))
      (hm : IsMaxOn F (realBox (fun _ => 0) (u 0)) x) (k : ℕ) (hk : k≤N) :
      x∈realBox (fun _ => 0) (u k) ∧ IsMaxOn F (realBox (fun _ => 0) (u k)) x := by
    induction k with
    | zero => exact ⟨hx,hm⟩
    | succ k ih =>
      obtain ⟨ha,hb0⟩ := ih (by omega)
      have hS := hStep k (by omega)
      exact lossBox_tighten A hs b n W hb hb' hN hW (fun _ => le_rfl) ha hb0 (fun _ => le_rfl)
        (fun i => (hS i).2.1) (fun i => (hS i).1) (fun _ => Or.inl rfl) (fun i => (hS i).2.2)
  exact reduce_to_box_max h0 hF (fun x hx hm => (hkeep x hx hm N le_rfl).1)
    (fun x hx => lossBox_homogeneous A hs hA b n W p d (u N) q hq hN hW hP hd hR hE hx)

end Response.SATSign
