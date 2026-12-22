module

public import CriticalQueryTrueResidualForestTraceControl
public import CriticalQueryTrueResidualForestSpectralCore
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_trace_control_all_large_holes (R H : Finset X) (G : SimpleGraph X)
    (hHR : H⊆R) (hSize : 8≤H.card) (hHalf : R.card≤2*H.card)
    (d a : ℝ) (hd : 0<d) (ha : 0<a) (ha1 : a≤1/16)
    (haSmall : a^(1/3:ℝ)≤1/26624)
    (hT : forestTraceControl R G d a) :
    let q := forestActualMeanDegree R G/(R.card:ℝ)
    (∀ f : X→ℝ,
      forestSq H (forestKernelApply H (fun x y=>forestAdjMatrix G x y-q) f)≤
        (13*d^2*a^(1/3:ℝ))*forestSq H f) ∧
    ∃ K⊆H, (∀ x ∈ K,d/8≤forestHostDegree K (forestAdjMatrix G) x) ∧
      ((H\K).card:ℝ)≤3328*(H.card:ℝ)*a^(1/3:ℝ) := by
  let q := forestActualMeanDegree R G/(R.card:ℝ)
  let A := forestAdjMatrix G
  let L := Real.sqrt (13*d^2*a^(1/3:ℝ))
  have hL : L^2=13*d^2*a^(1/3:ℝ) := Real.sq_sqrt (by positivity)
  have hHN : 0<(H.card:ℝ) := by exact_mod_cast (show 0<H.card by omega)
  have hRN : 0<(R.card:ℝ) := hHN.trans_le (by exact_mod_cast card_le_card hHR)
  have hD : 0<forestActualMeanDegree R G := (half_pos hd).trans_le hT.1
  have hQ : 0<q := div_pos hD hRN
  have hB : d/4≤q*H.card := by
    have hC : (R.card:ℝ)≤2*(H.card:ℝ) := by exact_mod_cast hHalf
    unfold q
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ hRN).mpr ?_
    have hS := mul_le_mul_of_nonneg_left hC (show 0≤d/4 by positivity)
    have hV := mul_le_mul_of_nonneg_right hT.1 hHN.le
    linarith only [hS,hV]
  have hSpec := forest_spectral_of_excess_on_mean_good R G d a hd ha ha1 hRN hT.1 hT.2.2
  have hO (f : X→ℝ) : forestSq R (forestKernelApply R (fun x y=>A x y-q) f)≤L^2*forestSq R f := by
    rw [hL]
    exact hSpec f
  have hP (f : X→ℝ) : forestSq H (forestKernelApply H (fun x y=>A x y-q) f)≤L^2*forestSq H f :=
    forest_signed_kernel_compression H R hHR _ L hO f
  constructor
  · intro f
    simpa only [hL] using hP f
  have hB2 := pow_le_pow_left₀ (show 0≤d/4 by positivity) hB 2
  have hGap : 128*L^2≤(q*H.card)^2 := by
    rw [hL]
    have hS := mul_le_mul_of_nonneg_left haSmall (sq_nonneg d)
    nlinarith only [hS,hB2]
  have hA (x : X) (_hx : x∈H) (y : X) (_hy : y∈H) : 0≤A x y := by
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  obtain ⟨K,hKH,hK,hR⟩ := forest_spectral_core H A q L hSize hQ hGap hA hP
  refine ⟨K,hKH,?_,?_⟩
  · intro x hx
    exact (show d/8≤q*H.card/2 by linarith only [hB]).trans (hK x hx)
  · have hR' := (mul_le_mul_of_nonneg_left hB2 (Nat.cast_nonneg ((H\K).card))).trans hR
    rw [hL] at hR'
    have hPositive : 0<(d/4)^2 := sq_pos_of_pos (by positivity)
    apply (mul_le_mul_iff_left₀ hPositive).mp
    convert hR' using 1
    ring
end
end JSP960.CriticalQuery.FixedSample
