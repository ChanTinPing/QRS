import BookPrivateCavityBFLForwardDegreeUniform
import BookPrivateCavityThinWheelInstantiation

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open Filter
open scoped Topology

theorem eventually_degree_cut_budget {gamma eta : ℝ} (heta : 0 < eta)
    (hgap : eta < gamma) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (m delta : ℝ) (n : ℕ), 0<m → 3≤m-3*(n:ℝ) →
      N^(-(1/2:ℝ))≤(m-3*(n:ℝ))/m → 0≤delta → delta≤N^(-gamma) →
      delta≤1/2 ∧
      delta*(Real.log m-Real.log (m-3*(n:ℝ))) ≤ N^(1-eta)/(32*(2*N)) ∧
      (N^(1-eta))^2*((m-3*(n:ℝ))/m)/(144*(2*N)) ≥ N^(1/2-2*eta)/288 ∧
      N^(1-eta) ≤ N := by
  have hgamma : 0 < gamma := by linarith
  have hLog := Asymptotics.IsLittleO.bound
    (isLittleO_log_rpow_atTop (show 0<gamma-eta by linarith))
    (show (0:ℝ)<1/32 by norm_num)
  have hDelta := (tendsto_rpow_neg_atTop hgamma).eventually
    (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog,hDelta] with N hN hLogN hDN
  intro m delta n hm hm' hp hdelta hd
  let P := (m-3*(n:ℝ))/m
  have hNp : 0<N := by linarith
  have hmp : 0<m-3*(n:ℝ) := by linarith
  have hp0 : 0<P := div_pos hmp hm
  have hlogBound : Real.log m-Real.log (m-3*(n:ℝ)) ≤ Real.log N/2 := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hp
    change Real.log (N^(-(1/2:ℝ))) ≤ Real.log P at hh
    rw [Real.log_rpow hNp,Real.log_div hmp.ne' hm.ne'] at hh
    linarith only [hh]
  rw [Real.norm_of_nonneg (Real.log_nonneg hN),Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] at hLogN
  have hM1 : delta*(Real.log m-Real.log (m-3*(n:ℝ))) ≤ N^(-eta)/64 := by
    calc
      _ ≤ delta*(Real.log N/2) := mul_le_mul_of_nonneg_left hlogBound hdelta
      _ ≤ N^(-gamma)*(Real.log N/2) := mul_le_mul_of_nonneg_right hd (div_nonneg (Real.log_nonneg hN) (by norm_num))
      _ ≤ N^(-gamma)*((1/32)*N^(gamma-eta)/2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogN (by norm_num))
          (Real.rpow_nonneg hNp.le _)
      _ = _ := by
        rw [show N^(-gamma)*((1/32)*N^(gamma-eta)/2) =
          (N^(-gamma)*N^(gamma-eta))/64 by ring,← Real.rpow_add hNp]
        congr 1
        ring
  have hea : N^(1-eta)/(32*(2*N))=N^(-eta)/64 := by
    rw [show 1-eta= -eta+1 by ring,Real.rpow_add hNp,Real.rpow_one]
    field_simp [hNp.ne']
    ring
  have hM2 : N^(1/2-2*eta)/288 ≤ (N^(1-eta))^2*P/(144*(2*N)) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity))
    apply le_of_eq
    symm
    change (N^(1-eta))^2*N^(-(1/2:ℝ))/(144*(2*N)) = _
    rw [← Real.rpow_natCast (N^(1-eta)),← Real.rpow_mul hNp.le,← Real.rpow_add hNp]
    norm_num only [Nat.cast_ofNat]
    rw [show (1-eta)*2 + -(1/2:ℝ) = (1/2-2*eta)+1 by ring,Real.rpow_add hNp,Real.rpow_one]
    field_simp [hNp.ne']
    ring
  have hU : N^(1-eta) ≤ N := by
    calc
      _ ≤ N^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = _ := Real.rpow_one N
  exact ⟨hd.trans hDN,hea.symm ▸ hM1,hM2,hU⟩

theorem eventually_degree_error_is_superpoly {eta K : ℝ} (heta : eta < 1/4) :
    ∀ᶠ N : ℝ in atTop,
      2*N*Real.exp (-N^(1/2-2*eta)/288) ≤ 2*N^(-K) := by
  have hE : 0 < 1/2-2*eta := by linarith
  have hLog := Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop hE)
    (show 0 < 1/(288*(|K+1|+1)) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog] with N hN hL
  have hn : 0 < N := by linarith
  have hNl : 0 ≤ Real.log N := Real.log_nonneg hN
  rw [Real.norm_of_nonneg hNl,Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hL
  have hx : (K+1)*Real.log N ≤ N^(1/2-2*eta)/288 := by
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ |K+1|+1 by positivity)
    have he : (|K+1|+1)*(1/(288*(|K+1|+1))*N^(1/2-2*eta)) = N^(1/2-2*eta)/288 := by
      field_simp [show |K+1|+1≠0 by positivity]
      ring
    rw [he] at hh
    exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (K+1)]) hNl).trans hh
  have hExp := Real.exp_le_exp.mpr (show -N^(1/2-2*eta)/288 ≤ (-(K+1))*Real.log N by linarith only [hx])
  rw [mul_comm (-(K+1)),← Real.rpow_def_of_pos hn] at hExp
  calc
    _ ≤ 2*N*N^(-(K+1)) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by
      rw [mul_assoc,show N*N^(-(K+1)) = N^(1:ℝ)*N^(-(K+1)) by rw [Real.rpow_one],
        ← Real.rpow_add hn,show (1:ℝ)+ -(K+1) = -K by ring]

/-- Polynomially thin true all-degree control; the only stochastic
guard is the shared live-edge codegree corridor. -/
theorem eventually_actual_degrees_thin {gamma eta K : ℝ}
    (heta0 : 0 < eta) (heta : eta < 1/4) (hgap : eta < gamma) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (T : Finset Offer) (V : Finset ℕ) (stop : TrackingState → Prop)
        (m delta : ℝ) (n : ℕ) (s : TrackingState),
      (V.card:ℝ)≤N → s.graph.Nodup → 0<m → 3≤m-3*(n:ℝ) → s.index=0 →
      N^(-(1/2:ℝ))≤(m-3*(n:ℝ))/m → 0≤delta → delta≤N^(-gamma) →
      (∀ v∈V,(degree s.graph v:ℝ)≤N) →
      (∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
        (z.graph.toFinset.card:ℝ)=m-3*(z.index:ℝ) ∧
        ∃ D > 0, ∀ e ∈ z.graph, (1-delta)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
          ((trackingWedges T z.graph e).card:ℝ) ≤ (1+delta)*D) →
      let p (i : ℕ) := (m-3*(i:ℝ))/m;
      trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
        (fun z => ∃ v∈V, z.index ≤ n ∧ N^(1-eta) ≤ |(degree z.graph v:ℝ)/p z.index-
          (degree s.graph v:ℝ)|) n s ≤ 2*N^(-K) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_degree_cut_budget heta0 hgap, eventually_degree_error_is_superpoly (K:=K) heta] with
    N hN hB hS T V stop m delta n s hV hNd hm hm3 h0 hp hd hD hInit hG
  have hn : 0 < N := by linarith
  obtain ⟨hδsmall,hδlog,hRate,hSmall⟩ := hB m delta n hm hm3 hp hd hD
  have hH := allDegrees_normalized_hit_exponential T V stop m delta (N^(1-eta)) (2*N) n s
    hNd hm hm3 h0 hd hδsmall (Real.rpow_nonneg hn.le _) (by positivity)
    (fun v hv => by linarith only [hInit v hv,hSmall]) hδlog hG
  refine hH.trans (le_trans ?_ hS)
  apply mul_le_mul
  · linarith only [hV]
  · apply Real.exp_le_exp.mpr
    dsimp only
    convert neg_le_neg hRate using 1 <;> ring
  · positivity
  · positivity

end JSP960.BookPrivateCavity


