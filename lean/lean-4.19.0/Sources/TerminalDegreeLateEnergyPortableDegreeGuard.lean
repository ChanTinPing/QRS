module

public import TerminalDegreeLateEnergyPortableWheel
public import TerminalDegreeLateEnergyPortableRisk
public import BookPrivateCavityBFLActualDegree
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival IntegerCut
open scoped Topology Classical
noncomputable section

def portableDegreeBad (η : ℝ) (N : ℕ) (z : TrackingState) : Prop :=
  ∃ v∈range N,z.index≤actualCut η N ∧
    3*((N:ℝ)*sharedBFLp N z.index)<(degree z.graph v:ℝ)

set_option maxHeartbeats 2500000 in
theorem eventually_portable_degree_cap_before_rows {η a b : ℝ}
    (hη : 0≤η) (hη1 : η≤1/2) (hb : 0<b) (hb4 : b<1/4) (hba : b<a) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z=>¬portableLiveRowGuard η N ((N:ℝ)^(-a)) z.index z.graph ∨ actualCut η N≤z.index)
        (portableDegreeBad η N) (actualCut η N) (physicalCompleteTrackingState N)≤2*(N:ℝ)^(-K) := by
  have hCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hD := hCast.eventually (eventually_actual_degrees_thin (gamma:=a) (K:=K) hb hb4 hba)
  filter_upwards [hD,eventually_ge_atTop (12:ℕ)] with N hDN hN
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := actualCut η N
  let p := sharedBFLp N
  let m₀ := lowerCommonM₀ N
  let stop (z : TrackingState) := ¬portableLiveRowGuard η N (x^(-a)) z.index z.graph
  have hx12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hx1 : 1≤x := by change (1:ℝ)≤N; linarith
  have hx : 0<x := by linarith
  have hm₀ : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hP := integer_cut_polynomial_corridor hη hη1 hN
  have hp : x^(-(1/2:ℝ))≤p H :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -(1/2:ℝ)≤η-1/2)).trans hP.1
  have hm : 3≤m₀-3*(H:ℝ) := by
    refine le_trans ?_ (integer_cut_log_and_edges hη hη1 hN).1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hx12] : (3:ℝ)^2≤N)
  have hInit (v : ℕ) (hv : v∈range N) : (degree s.graph v:ℝ)≤x := by
    change (degree (physicalCompleteGraph N) v:ℝ)≤(N:ℝ)
    rw [physicalCompleteGraph_degree N v (mem_range.mp hv)]
    exact_mod_cast (Nat.sub_le N 1)
  have hStep := hDN T (range N) stop m₀ (x^(-a)) H s (by simp [x])
    (physicalCompleteStateOK_start N).1 hm₀ hm rfl hp (Real.rpow_nonneg hx.le _) le_rfl
    hInit (by
      intro z hstop hH
      have hG : portableLiveRowGuard η N (x^(-a)) z.index z.graph := Classical.not_not.mp hstop
      obtain ⟨hNo,hMass,_,D,hD,hRows⟩ :=
        t4_arbitrary_cut_good_rows hη hη1 N hN a z.index z.graph hG.1 hG.2.1 hG.2.2
      exact ⟨hNo,hMass,D,(Real.rpow_pos_of_pos hx _).trans_le hD,hRows⟩)
  let P (z : TrackingState) := ∃ v∈range N, z.index ≤ H ∧
    x^(1-b) ≤ |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|
  have hInc : ∀ z, portableDegreeBad η N z → P z := by
    rintro z ⟨v,hv,hi,hBad⟩
    refine ⟨v,hv,hi,?_⟩
    have hp0 : 0<p z.index := by
      have ht : (z.index:ℝ)≤H := by exact_mod_cast hi
      have hhp : 0<m₀-3*(z.index:ℝ) := by linarith
      exact div_pos hhp hm₀
    have hBad' : 3*x<(degree z.graph v:ℝ)/p z.index := by
      apply (lt_div_iff₀ hp0).2
      convert hBad using 1
      ring
    have hPow : x^(1-b)≤x := by
      nth_rw 2 [←Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hh := le_abs_self ((degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ))
    linarith only [hInit v hv,hBad',hPow,hh,hx]
  exact (trackingHit_mono T ∅ (fun z=>stop z ∨ H≤z.index) _ _ hInc H s).trans hStep

#print axioms eventually_portable_degree_cap_before_rows
end
end JSP960.BookPrivateCavity.SameM
