module

public import BookPrivateCavitySameMStaticPositiveT4EdgeConcentration
public import BookPrivateCavitySameMStaticObservedCenterL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants Reservoir
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

theorem finiteWeightedMean_pushforward_exact {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X→ℝ) (f : X→Y) (v : Y→ℝ) :
    finiteWeightedMean (finitePushMass w f) v=finiteWeightedMean w (fun x=> v (f x)) := by
  classical
  unfold finiteWeightedMean finitePushMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun h=>False.elim (h (mem_univ _))

theorem finiteWeightedMean_fullWeight_exact {X : Type*} [Fintype X] [DecidableEq X]
    (P : OutcomeLaw X) (v : X→ℝ) : finiteWeightedMean (fullWeight P) v=mean P v := by
  classical
  unfold finiteWeightedMean fullWeight mean
  rw [←sum_subset (subset_univ P.outcomes)]
  · exact sum_congr rfl (fun r hr=>by simp [hr])
  · intro r _ hr
    simp [hr]

def t4DensityScale (m : ℕ) : ℝ :=
  t4FreeB*Real.sqrt ((m:ℝ)/((m:ℝ)+2))

theorem t4_scaled_density_rankCarrier (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    scaledObservedDensity (physicalStaticRankCarrier V r)=
      t4DensityScale (Fintype.card V)*((t4CountEdges (Fintype.card V+2) r:ℝ)/
        t4MeanScale (Fintype.card V+2)) := by
  let m := Fintype.card V
  have hm : 0≤(m:ℝ) := by positivity
  have hn : 0<(m:ℝ)+2 := by positivity
  have hs : 0<Real.sqrt ((m:ℝ)+2) := Real.sqrt_pos.mpr hn
  have hb : 0<t4FreeB := by unfold t4FreeB; positivity
  unfold scaledObservedDensity t4DensityScale
  rw [static_observedDensity_from_edge_count,rankCarrier_edgeCount_eq,
    t4_meanScale_sqrt_form _ (by omega)]
  simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
  rw [Real.sqrt_div hm]
  have hS : (Real.sqrt ((m:ℝ)+2))^2=(m:ℝ)+2 := Real.sq_sqrt hn.le
  let M : ℝ := t4CountEdges (m+2) r
  change Real.sqrt (m:ℝ)*(2*M/(((m:ℝ)+2)*(((m:ℝ)+2)-1))) =
    (t4FreeB*(Real.sqrt (m:ℝ)/Real.sqrt ((m:ℝ)+2)))*
      (M/((t4FreeB/2)*(((m:ℝ)+2)-1)*Real.sqrt ((m:ℝ)+2)))
  calc
    _ = Real.sqrt (m:ℝ)*(2*M/((Real.sqrt ((m:ℝ)+2))^2*(((m:ℝ)+2)-1))) := by rw [hS]
    _ = _ := by
      field_simp [hs.ne',hb.ne',show (m:ℝ)+2-1≠0 by linarith]
      ring_nf
      rw [show (2:ℝ)+(m:ℝ)=(m:ℝ)+2 by ring,hS]
      ring

theorem t4_densityScale_tendsto : Tendsto t4DensityScale atTop (𝓝 t4FreeB) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hRat : Tendsto (fun m : ℕ=>(m:ℝ)/((m:ℝ)+2)) atTop (𝓝 1) := by
    have h := (ht.const_div_atTop (2:ℝ)).const_sub (1:ℝ)
    simp only [sub_zero] at h
    apply h.congr
    intro m
    have hm : 0<((m:ℝ)+2) := by positivity
    field_simp [hm.ne']
  simpa only [t4DensityScale,Real.sqrt_one,mul_one] using hRat.sqrt.const_mul t4FreeB

theorem t4_edge_relative_variance_tendsto :
    Tendsto (fun n=>mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n-1)^2))
      atTop (𝓝 0) := by
  have ht : Tendsto t4FixedRateT atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0<t4FixedRateA/4 by linarith [t4_rate_constants.1])).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    change Tendsto (fun n : ℕ => (n:ℝ)^(-t4FixedRateA/4)) atTop (𝓝 0)
    rw [neg_div]
    exact h
  have hUp := ht.const_mul (3*max t4MomentC1 t4MomentC2)
  simp only [mul_zero] at hUp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall (fun n=>by
      unfold mean
      exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr) (sq_nonneg _)))
  · exact t4_edge_relative_variance

theorem actual_static_scaled_density_L2
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) :
    Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i))
      (fun G=>(scaledObservedDensity G-t4FreeB)^2)) atTop (𝓝 0) := by
  classical
  let m (i : ℕ) := Fintype.card (W i)
  let n (i : ℕ) := m i+2
  let c (i : ℕ) := t4DensityScale (m i)
  have hn : Tendsto n atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hc : Tendsto c atTop (𝓝 t4FreeB) := t4_densityScale_tendsto.comp hInf
  have hv := t4_edge_relative_variance_tendsto.comp hn
  have hV := ((hc.pow 2 |>.const_mul (2:ℝ)).mul hv).add
    ((hc.sub_const t4FreeB).pow 2 |>.const_mul (2:ℝ))
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at hV
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV
  · exact Eventually.of_forall (fun i=>by
      unfold finiteWeightedMean
      exact sum_nonneg (fun G _=>mul_nonneg (actualPhysicalStaticMass_nonneg _ G) (sq_nonneg _)))
  · filter_upwards with i
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [finiteWeightedMean_pushforward_exact,finiteWeightedMean_fullWeight_exact]
    let D := t4RankN (n i)
    change mean D (fun r=>(scaledObservedDensity (physicalStaticRankCarrier (W i) r)-t4FreeB)^2)≤_
    simp_rw [t4_scaled_density_rankCarrier]
    have hPt (r : ActualRank (physicalCompleteOffers (n i))) :
        (c i*((t4CountEdges (n i) r:ℝ)/t4MeanScale (n i))-t4FreeB)^2≤
        (2*(c i)^2)*((t4CountEdges (n i) r:ℝ)/t4MeanScale (n i)-1)^2+2*(c i-t4FreeB)^2 := by
      let x := (t4CountEdges (n i) r:ℝ)/t4MeanScale (n i)
      have h : c i*x-t4FreeB=c i*(x-1)+(c i-t4FreeB):=by ring
      rw [h]
      nlinarith only [sq_nonneg (c i*(x-1)-(c i-t4FreeB))]
    let f (r : ActualRank (physicalCompleteOffers (n i))) := (t4CountEdges (n i) r:ℝ)/t4MeanScale (n i)
    change mean D (fun r=>(c i*f r-t4FreeB)^2)≤
      2*(c i)^2*mean D (fun r=>(f r-1)^2)+2*(c i-t4FreeB)^2
    unfold mean
    calc
      _ ≤ ∑ r∈D.outcomes,D.weight r*(2*(c i)^2*(f r-1)^2+2*(c i-t4FreeB)^2) :=
        sum_le_sum (fun r hr=>mul_le_mul_of_nonneg_left (hPt r) (D.weight_nonneg r hr))
      _ = _ := by
        simp_rw [mul_add]
        rw [sum_add_distrib,mul_sum]
        congr 1
        · exact sum_congr rfl (fun _ _=>by ring)
        · rw [←sum_mul,D.total,one_mul]

end
end JSP960.BookPrivateCavity.SameM
