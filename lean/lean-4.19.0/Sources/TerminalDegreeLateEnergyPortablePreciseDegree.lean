module

public import TerminalDegreeLateEnergyPortableBFLNumerics
public import BookPrivateCavityBFLActualDegree
@[expose] public section
namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology

open JSP960.BookPrivateCavity.SameM
noncomputable def portableBFLDegreeBad (cutoff : ℝ) (N : ℕ) (η : ℝ) (z : TrackingState) : Prop :=
  ∃ v∈Finset.range N,z.index≤actualCut cutoff N ∧
    (2*(N:ℝ)^(-η))*((N:ℝ)*sharedBFLp N z.index)≤|(degree z.graph v:ℝ)-(N:ℝ)*sharedBFLp N z.index|

set_option maxHeartbeats 2200000 in
theorem eventually_portableBFL_degree_before_strips
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ γ' η : ℝ} (hΓ : γ'<γ) (hη : 0<η) (hη4 : η<1/4) (hηγ' : η<γ') (q : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (portableBFLDegreeBad cutoff N η) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let C := bflSignedWeight M 1 0
  have hC : 0≤C := by dsimp [C,bflSignedWeight]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hΓ)).eventually_ge_atTop C)
  have hD := hCast.eventually (eventually_actual_degrees_thin (gamma:=γ') (K:=q+1) hη hη4 hηγ')
  filter_upwards [hD,hGrow,eventually_ge_atTop (12:ℕ)] with N hDN hGrowN hN
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := actualCut cutoff N
  let p := sharedBFLp N
  let m₀ := (N.choose 2:ℝ)
  let good := portableBFLBeforeStrips cutoff N M γ
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  have hx12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hx1 : 1≤x := by change (1:ℝ)≤N; linarith
  have hx : 0<x := by linarith
  have hCδ : C*x^(-γ)≤x^(-γ') := by
    have HH := mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hx.le (-γ))
    change C*x^(-γ)≤x^(γ-γ')*x^(-γ) at HH
    rw [← Real.rpow_add hx,show γ-γ'+ -γ = -γ' by ring] at HH
    exact HH
  have hm₀ : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hp : x^(-(1/2:ℝ))≤p H :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (le_add_of_nonneg_right (by positivity : 0≤1/(M:ℝ)))).trans
      (portableBFL_density_ceil hN le_rfl hc hc1 hMcut)
  have hm : 3≤m₀-3*(H:ℝ) := by
    refine le_trans ?_ (integer_cut_log_and_edges hc hc1 hN).1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hx12] : (3:ℝ)^2≤N)
  have hInit (v : ℕ) (hv : v∈Finset.range N) : (degree s.graph v:ℝ)≤x := by
    change (degree (physicalCompleteGraph N) v:ℝ)≤(N:ℝ)
    rw [physicalCompleteGraph_degree N v (Finset.mem_range.mp hv)]
    exact_mod_cast (Nat.sub_le N 1)
  have hStep := hDN T (Finset.range N) stop m₀ (x^(-γ')) H s (by simp [x])
    (physicalCompleteStateOK_start N).1 hm₀ hm rfl hp (Real.rpow_nonneg hx.le _) le_rfl
    hInit (by
      intro z hstop hH
      have hG : good z.index z.graph := Classical.not_not.mp hstop
      obtain ⟨hNo,hMass,_,_,hRows⟩ := portableBFL_state_live hN hM hc hc1 hMcut hG
      have hp0 : 0<p z.index := (Real.rpow_pos_of_pos hx _).trans_le
        (portableBFL_density_ceil hN hH.le hc hc1 hMcut)
      refine ⟨hNo,hMass,sharedBFLD N z.index,mul_pos hx (pow_pos hp0 2),?_⟩
      intro e he
      have hZ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hc hc1 hMcut).2
      have hδ := (mul_le_mul_of_nonneg_left hZ hC).trans hCδ
      have hh := abs_le.mp ((hRows e he).trans
        (mul_le_mul_of_nonneg_right hδ (show 0≤sharedBFLD N z.index by unfold sharedBFLD; positivity)))
      constructor <;> linarith only [hh.1,hh.2])
  let P (z : TrackingState) := ∃ v∈Finset.range N, z.index ≤ H ∧
    x^(1-η) ≤ |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|
  have hP : trackingHit T ∅ stop P H s≤2*x^(-(q+1)) := by
    rw [trackingHit_accepted_cutoff T ∅ stop P H (fun _ ⟨_,_,hi,_⟩ => hi) H H s le_rfl (by omega)]
    exact hStep
  have hInc : ∀ z, portableBFLDegreeBad cutoff N η z → P z := by
    rintro z ⟨v,hv,hi,hD⟩
    refine ⟨v,hv,hi,?_⟩
    have hp0 : 0<p z.index := (Real.rpow_pos_of_pos hx _).trans_le
      (portableBFL_density_ceil hN hi hc hc1 hMcut)
    have hEtaOne : 1≤x^(1-η) := by
      nth_rw 1 [←Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (show (0:ℝ)≤1-η by linarith only [hη4])
    have hE : x*x^(-η)=x^(1-η) := by
      nth_rw 1 [←Real.rpow_one x]
      rw [← Real.rpow_add hx, sub_eq_add_neg]
    have hAbs : |(degree z.graph v:ℝ)-x*p z.index| =
      p z.index * |(degree z.graph v:ℝ)/p z.index-x| := by
      have he : (degree z.graph v:ℝ)-x*p z.index =
          p z.index * ((degree z.graph v:ℝ)/p z.index-x) := by
        field_simp [hp0.ne']; ring
      rw [he,abs_mul,abs_of_pos hp0]
    change 2*x^(-η)*(x*p z.index)≤|(degree z.graph v:ℝ)-x*p z.index| at hD
    rw [hAbs,show 2*x^(-η)*(x*p z.index)=p z.index*(2*(x*x^(-η))) by ring,hE] at hD
    have hD' := (mul_le_mul_left hp0).mp hD
    have hc : (degree s.graph v:ℝ)=x-1 := by
      change (degree (physicalCompleteGraph N) v:ℝ)=(N:ℝ)-1
      rw [physicalCompleteGraph_degree N v (Finset.mem_range.mp hv),Nat.cast_sub (by omega : 1≤N)]
      norm_num
    rw [hc]
    have hh : |(degree z.graph v:ℝ)/p z.index-x|≤|(degree z.graph v:ℝ)/p z.index-(x-1)|+1 := by
      rw [show (degree z.graph v:ℝ)/p z.index-x =
        ((degree z.graph v:ℝ)/p z.index-(x-1))-1 by ring]
      simpa only [abs_one] using abs_sub ((degree z.graph v:ℝ)/p z.index-(x-1)) (1:ℝ)
    linarith only [hD',hh,hEtaOne]
  refine ((trackingHit_mono T ∅ stop _ _ hInc H s).trans hP).trans ?_
  rw [show -(q+1)= -q + -1 by ring,Real.rpow_add hx,Real.rpow_neg_one]
  rw [show 2*(x^(-q)*x⁻¹)=(2*x⁻¹)*x^(-q) by ring]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
  rw [←div_eq_mul_inv]
  exact (div_le_one hx).mpr (by change (2:ℝ)≤N; linarith)

#print axioms eventually_portableBFL_degree_before_strips
end JSP960.BookPrivateCavity
