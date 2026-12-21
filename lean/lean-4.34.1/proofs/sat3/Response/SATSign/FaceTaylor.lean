module

public import Response.SATSign.FaceJoin
@[expose] public section

namespace Response.SATSign
open Set Finset Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem convex_support {L : ℝ → ℝ} {s : Set ℝ} {x y d : ℝ}
    (hL : ConvexOn ℝ s L) (hx : x∈s) (hy : y∈s) (hd : HasDerivAt L d x) :
    L x+d*(y-x)≤L y := by
  rcases lt_trichotomy x y with h|e|h
  · have hd' := hL.le_slope_of_hasDerivAt hx hy h hd
    change d ≤ (y-x)⁻¹*(L y-L x) at hd'
    have hS := (le_div_iff₀ (sub_pos.mpr h)).mp (by simpa [div_eq_mul_inv,mul_comm] using hd')
    linarith
  · simp [e]
  · have hd' := hL.slope_le_of_hasDerivAt hy hx h hd
    change (x-y)⁻¹*(L x-L y) ≤ d at hd'
    have hS := (div_le_iff₀ (sub_pos.mpr h)).mp (by simpa [div_eq_mul_inv,mul_comm] using hd')
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem convex_weightedLoss (b : ℝ) (n W : ι → ℝ) (i : ι)
    (hb : 0≤b) (hb' : b<1/2) (hn : 0<n i) (hW : 0<W i) :
    ConvexOn ℝ (Ici 0) (weightedLoss b n W i) := by
  have hdom {y : ℝ} (hy : y∈Ici (0:ℝ)) : 0<(n i)^2+y :=
    add_pos_of_pos_of_nonneg (by positivity) hy
  have hd {x : ℝ} (hx : x∈Ici (0:ℝ)) :=
    weightedLoss_slope b n W i (hdom hx)
  have he {x : ℝ} (hx : x∈Ici (0:ℝ)) :
      HasDerivAt (deriv (weightedLoss b n W i))
        (((2-3*b-b*(n i/Real.sqrt ((n i)^2+x))^2)/(4*Real.sqrt ((n i)^2+x)))/W i) x := by
    have hh : deriv (weightedLoss b n W i) =ᶠ[nhds x] weightedLossD b n W i := by
      have hb' : ∀ᶠ y in nhds x, 0<(n i)^2+y :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (hdom hx))
      filter_upwards [hb'] with y hy
      exact (weightedLoss_slope b n W i hy).deriv
    exact hh.hasDerivAt_iff.mpr ((loss_deriv2 (b:=b) (hdom hx)).div_const _)
  apply convexOn_of_deriv2_nonneg (convex_Ici _) ((by unfold weightedLoss loss; fun_prop : Continuous (weightedLoss b n W i)).continuousOn)
  · intro x hx
    exact (hd (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (he (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    change 0 ≤ deriv (deriv (weightedLoss b n W i)) x
    rw [(he hx').deriv]
    have hm : n i≤Real.sqrt ((n i)^2+x) :=
      (Real.le_sqrt (hn.le) (add_nonneg (sq_nonneg _) hx')).mpr (le_add_of_nonneg_right (show 0 ≤ x from hx'))
    have hmp : 0<Real.sqrt ((n i)^2+x) := Real.sqrt_pos.2 (hdom hx')
    have hnq := pow_le_pow_left₀ (div_nonneg hn.le hmp.le) ((div_le_one hmp).2 hm) 2
    have hp := mul_le_mul_of_nonneg_left hnq hb
    apply div_nonneg (div_nonneg _ (by positivity)) hW.le
    linarith only [hp,hb']

omit [DecidableEq ι] in
theorem bilinearRows_cross (A : ι → ι → ℝ) (x v : ι → ℝ) :
    bilinearRows A v x = ∑ i,rowResponse A x i*v i := by
  unfold bilinearRows rowResponse
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
theorem bilinearRows_abs_bound (A : ι → ι → ℝ) (v r : ι → ℝ) (h : ∀ i,|v i|≤r i) :
    bilinearRows A v v ≤ bilinearRows (fun i j => |A i j|) r r := by
  unfold bilinearRows
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  refine (le_abs_self _).trans ?_
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)) (h j)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (h i)))

omit [DecidableEq ι] in
/-- For a score with arbitrary signed symmetric A, the true loss is paid
using a supporting plane. Only the quadratic remainder uses |A|. This
keeps signed cancellations in the centre and gradient terms. -/
theorem faceScore_center_bound (A : ι → ι → ℝ) (hA : ∀ i j,A i j=A j i)
    (L : ι → ℝ → ℝ) (d c r v : ι → ℝ) (hv : ∀ i,|v i|≤r i)
    (hL : ∀ i,L i (c i)+d i*v i≤L i (c i+v i)) :
    faceScore A L (c+v) ≤ faceScore A L c +
      bilinearRows (fun i j => |A i j|) r r +
        ∑ i,|2*rowResponse A c i-d i| * r i := by
  have hQ := bilinearRows_abs_bound A v r hv
  have hG : (∑ i,(2*rowResponse A c i-d i)*v i) ≤
      ∑ i,|2*rowResponse A c i-d i| * r i := by
    apply sum_le_sum
    intro i _
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))
  have hP := sum_le_sum (s := univ) (fun i _ => hL i)
  rw [sum_add_distrib] at hP
  unfold faceScore
  rw [bilinearRows_split,bilinearRows_symm A hA c v]

  rw [bilinearRows_cross A c v]
  simp only [Pi.add_apply]
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at hG
  linarith only [hQ,hG,hP]

/-- Derivative interval endpoints certify the largest absolute gradient
without assuming a sign of the reported centre response. -/
theorem grad_interval_bound {G d lo hi : ℝ} (hd₁ : lo≤d) (hd₂ : d≤hi) :
    |G-d|≤max |G-lo| |G-hi| := by
  apply abs_le.mpr
  constructor
  · have he : hi-G ≤ |G-hi| := by
      rw [abs_sub_comm G hi]
      exact le_abs_self _
    have h := he.trans (le_max_right |G-lo| |G-hi|)
    linarith
  · exact (sub_le_sub_left hd₁ G).trans ((le_abs_self _).trans (le_max_left _ _))

omit [DecidableEq ι] in
theorem faceLoss_center_bound (A : ι → ι → ℝ) (hA : ∀ i j,A i j=A j i)
    (b : ℝ) (n W c r v : ι → ℝ) (hb : 0≤b) (hb' : b<1/2)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i) (hc : ∀ i,0≤c i) (hc' : ∀ i,0≤c i+v i)
    (hv : ∀ i,|v i|≤r i) :
    faceScore A (weightedLoss b n W) (c+v) ≤ faceScore A (weightedLoss b n W) c +
      bilinearRows (fun i j => |A i j|) r r +
        ∑ i,|2*rowResponse A c i-weightedLossD b n W i (c i)| * r i := by
  apply faceScore_center_bound A hA _ _ c r v hv
  intro i
  have hh := convex_support (convex_weightedLoss b n W i hb hb' (hn i) (hW i))
    (hc i) (hc' i) (weightedLoss_slope b n W i
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hn i)) (hc i)))
  rwa [add_sub_cancel_left] at hh

end Response.SATSign
