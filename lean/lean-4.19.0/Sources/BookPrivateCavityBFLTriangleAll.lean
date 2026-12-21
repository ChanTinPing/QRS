module

public import BookPrivateCavityBFLTriangleActual
public import RemovalTerminalLawEarlyTrackingInducedHorizon
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open scoped Topology BigOperators

set_option maxHeartbeats 1500000 in
theorem eventually_bflTriangle_all_indices {a γ b C : ℝ}
    (ha : 0<a) (hag : a<γ) (hgb : a+γ<2*b) (hb : b<1/2)
    (hC : 0≤C) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : Finset Offer) (stop : TrackingState→Prop)
      (m₀ : ℝ) (H : ℕ) (s : TrackingState),
      let x := (N:ℝ)
      let m (i : ℕ) := m₀-3*(i:ℝ)
      let p (i : ℕ) := m i/m₀
      let p₀ := x^(b-1/2)
      let z := x^(-γ)*p₀
      let ξ (i : ℕ) := x^(-a)*z/p i
      let δ (i : ℕ) := C*z/p i
      0<m₀ → 3≤m H → x^2/4≤m₀ → p₀≤p H → Real.log m₀-Real.log (m H)≤2*Real.log x →
      H+1≤N^2 →
      s.index=0 → ((liveProposals T s.graph).card:ℝ)=m₀*(x-2)/3 →
      (∀ w, ¬stop w → w.index<H → (liveProposals T w.graph).Nonempty →
        w.graph.Nodup ∧ (w.graph.toFinset.card:ℝ)=m w.index ∧
        ∀ e∈w.graph, |((trackingWedges T w.graph e).card:ℝ)-x*((w.graph.toFinset.card:ℝ)/m₀)^2|≤
          δ w.index*(x*((w.graph.toFinset.card:ℝ)/m₀)^2)) →
      trackingHit T ∅ stop
        (fun w => w.index ≤ H ∧ 2*ξ w.index*(x*(p w.index)^2) ≤
          |3*((liveProposals T w.graph).card:ℝ)/(m w.index)-x*(p w.index)^2|) H s ≤ x^(-k) := by
  have hEach := eventually_bflTriangle_horizon_actual ha hag hgb hb hC (k+2)
  filter_upwards [hEach,eventually_ge_atTop (2:ℕ)] with N hEachN hN
  intro T stop m₀ H s
  dsimp only
  intro hm₀ hmH hmLower hpLower hLog hH hs hInit hGood
  let x : ℝ := N
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let p₀ := x^(b-1/2)
  let z := x^(-γ)*p₀
  let ξ (i : ℕ) := x^(-a)*z/p i
  let δ (i : ℕ) := C*z/p i
  let Q (w : TrackingState) := ((liveProposals T w.graph).card:ℝ)
  let S (w : TrackingState) := Q w/(p w.index)^3
  let E := m₀*x/3
  let P (i : ℕ) (w : TrackingState) := w.index=i ∧ 2*ξ i*x*m₀/3≤|S w-E|
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hmp (j i : ℕ) (hji : j ≤ i) : m i ≤ m j := by
    have hij : (j:ℝ)≤(i:ℝ) := by exact_mod_cast hji
    dsimp [m]
    linarith only [hij]
  have hpp₀ (i : ℕ) (hi : i ≤ H) : 3≤m i := hmH.trans (hmp i H hi)
  have hpp (i : ℕ) (hi : i ≤ H) : 0<p i :=
    div_pos ((show (0:ℝ)<3 by norm_num).trans_le (hpp₀ i hi)) hm₀
  have hπ (j i : ℕ) (hji : j ≤ i) : p i ≤ p j :=
    div_le_div_of_nonneg_right (hmp j i hji) hm₀.le
  have hMono (i : ℕ) (hi : i ≤ H) :
      trackingHit T ∅ stop (P i) H s ≤ x^(-(k+2)) := by
    rw [trackingHit_accepted_cutoff T ∅ stop (P i) i (fun _ h => h.1.le) i H s hi (by omega)]
    have HH := hEachN T stop m₀ i s hm₀ (hpp₀ i hi) hmLower (hpLower.trans (hπ i H hi))
      ((sub_le_sub_left (Real.log_le_log (by exact (show (0:ℝ)<3 by norm_num).trans_le hmH)
        (hmp i H hi)) _).trans hLog) hs hInit (by
      intro w hw hwi hOffers
      obtain ⟨hn,hm,hrows⟩ := hGood w hw (hwi.trans_le hi) hOffers
      refine ⟨hn,hm,?_⟩
      intro e he
      have hd : δ w.index ≤ δ i := div_le_div_of_nonneg_left (show 0≤C*z by
        have hz : 0≤z := by dsimp [z,p₀]; positivity
        exact mul_nonneg hC hz) (hpp i hi) (hπ w.index i hwi.le)
      exact (hrows e he).trans (mul_le_mul_of_nonneg_right hd (by positivity)))
    exact (trackingHit_mono T ∅ (fun w => stop w ∨ i ≤ w.index) (P i)
      (fun w => w.index ≤ i ∧ 2*ξ i*x*m₀/3≤|S w-E|)
      (fun _ hw => ⟨hw.1.le,hw.2⟩) i s).trans HH
  have hIncl : ∀ w, w.index ≤ H ∧ 2*ξ w.index*(x*(p w.index)^2)≤
        |3*Q w/m w.index-x*(p w.index)^2| → ∃ i∈Finset.range (H+1), P i w := by
    rintro w ⟨hi,hQ⟩
    refine ⟨w.index,Finset.mem_range.mpr (by omega),rfl,?_⟩
    have hp := hpp w.index hi
    have hm : 0<m w.index := (show (0:ℝ)<3 by norm_num).trans_le (hpp₀ w.index hi)
    have hEq : 3*Q w/m w.index-x*(p w.index)^2 =
        (3*(p w.index)^2/m₀)*(S w-E) := by
      have hpEq : m w.index=m₀*p w.index := by dsimp [p]; field_simp
      unfold S E
      rw [hpEq]
      field_simp

    have hPos : 0<3*(p w.index)^2/m₀ := by positivity
    rw [hEq,abs_mul,abs_of_nonneg hPos.le] at hQ
    have hEq' : 2*ξ w.index*(x*(p w.index)^2) =
        (3*(p w.index)^2/m₀)*(2*ξ w.index*x*m₀/3) := by field_simp
    rw [hEq'] at hQ
    exact le_of_mul_le_mul_left hQ hPos
  refine (trackingHit_mono T ∅ stop _ _ hIncl H s).trans ?_
  refine (trackingHit_union (Finset.range (H+1)) T ∅ stop P H s).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (H+1), x^(-(k+2)) :=
      Finset.sum_le_sum fun i hi => hMono i (by have hh := Finset.mem_range.mp hi; omega)
    _ = ((H+1:ℕ):ℝ)*x^(-(k+2)) := by simp
    _ ≤ x^2*x^(-(k+2)) := by
      exact mul_le_mul_of_nonneg_right (by
        change ((H+1:ℕ):ℝ)≤(N:ℝ)^2
        exact_mod_cast hH) (Real.rpow_nonneg hx.le _)
    _ = x^(-k) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hx]
      congr 1
      push_cast
      ring

end JSP960.BookPrivateCavity

