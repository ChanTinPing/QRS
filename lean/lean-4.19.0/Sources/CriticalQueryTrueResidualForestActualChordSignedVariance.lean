module

public import CriticalQueryTrueResidualForestActualUniformL2
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_actual_clean_independent_chord
    (H : Finset X) (G : SimpleGraph X) (D v U T ω : ℝ)
    (b : ℕ) (c c' : ForestShape) (i : ForestPosition c) (j : ForestPosition c')
    (hc : c.maxWidth≤b) (hc' : c'.maxWidth≤b)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hv : 0≤v) (hv1 : v≤1)
    (hU : 0≤U) (hT : 0≤T) (hω : 0≤ω) (hω1 : ω≤1)
    (hMin : ∀ x∈H,D/2≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hvDeg : (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x/D-1)^2)/(H.card:ℝ)≤v)
    (η : ℝ) (hBudget : η+(b+1:ℕ)*U≤T)
    (hSmall : T+Real.exp T*T^2≤1/2) (hExp : Real.exp T*T≤1/2)
    (hωb : ((b+1:ℕ):ℝ)*ω≤1/16) :
    let A := forestAdjMatrix G
    let P := forestHostTransition H A
    let π := forestHostStationary H A
    let φ := forestHostField H A D
    let B := (3/2:ℝ)*((b+1:ℕ):ℝ)*√(2*v)
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    (∀ t,t.maxWidth≤b+1 → ∀ x∈H,|φ t x-1|≤η) →
    (∀ t,t.maxWidth≤b+1 → forestL2 H π (fun x=>φ t x-1)≤B) →
    (∀ t,t.maxWidth≤b+1 → (∀ x∈H,|forestBranchMessage H π P φ t x|≤U) ∧
      forestL2 H π (forestBranchMessage H π P φ t)≤4*ω*B) →
    |((∑ x∈H,∑ y∈H,forestMarkProb H G c none i x * forestMarkProb H G c' none j y * A x y)/
      (D/(H.card:ℝ)))-1|≤744*((b+1:ℕ):ℝ)^2*v := by
  dsimp only
  intro hOp hPhi hPhi2 hMsg
  let A := forestAdjMatrix G
  let d := √2*((3/2:ℝ)*((b+1:ℕ):ℝ)*√(2*v))
  let m := √2*(4*ω*((3/2:ℝ)*((b+1:ℕ):ℝ)*√(2*v)))
  let E := 2*(1+Real.exp T*T)*(d+((b+1:ℕ):ℝ)*m)
  let e := forestL2 H (fun _=>1/(H.card:ℝ)) (fun x=>forestHostDegree H A x/D-1)
  have hd : 0≤d := by unfold d; positivity
  have hm : 0≤m := by unfold m; positivity
  have hp (x : X) (hx : x∈H) : 0<forestHostDegree H A x := (half_pos hD).trans_le (hMin x hx)
  have h := forest_independent_multicomponent_marks_relative H G D c c' b i j hc hc' η U T d m
    hU hm hT hd hBudget hSmall hD hN hp hav hdeg ω hω hOp hPhi
    (fun t ht=>forest_uniform_l2_of_actual_stationary H A D hD hN hav hMin _ _ (hPhi2 t ht))
    (fun t ht=>(hMsg t ht).1)
    (fun t ht=>forest_uniform_l2_of_actual_stationary H A D hD hN hav hMin _ _ (hMsg t ht).2)
  refine h.trans ?_
  change 2*e*E+e^2*E^2+4*ω*E^2≤_
  have hE : 0≤E := by unfold E; positivity
  have he : 0≤e := Real.sqrt_nonneg _
  have hev : e≤√v := by
    unfold e forestL2 forestExpect
    apply Real.sqrt_le_sqrt
    rw [←mul_sum,one_div,mul_comm,←div_eq_mul_inv]
    exact hvDeg
  have hdEq : d=3*((b+1:ℕ):ℝ)*√v := by
    unfold d
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    linear_combination ((3/2:ℝ)*((b+1:ℕ):ℝ)*√v)*hs
  have hmEq : m=4*ω*d := by unfold m d; ring
  have hmUp : ((b+1:ℕ):ℝ)*m≤d/4 := by
    rw [hmEq]
    have h := mul_le_mul_of_nonneg_right hωb (show 0≤4*d by positivity)
    nlinarith only [h]
  have hEup : E≤12*((b+1:ℕ):ℝ)*√v := by
    have h1 : 2*(1+Real.exp T*T)≤3 := by linarith
    have h2 : d+((b+1:ℕ):ℝ)*m≤(5/4:ℝ)*d := by linarith
    have h3 := mul_le_mul h1 h2 (show 0≤d+((b+1:ℕ):ℝ)*m by positivity) (by norm_num : (0:ℝ)≤3)
    unfold E
    have h4 : 0≤((b+1:ℕ):ℝ)*√v := by positivity
    nlinarith only [h3,hdEq,h4]
  exact forest_actual_chord_marginal_scalar v e E ω (b+1) hv hv1 he hE hω1 (by omega) hEup hev

end
end JSP960.CriticalQuery.Predictable

