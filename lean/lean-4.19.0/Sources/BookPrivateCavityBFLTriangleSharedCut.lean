module

public import BookPrivateCavityBFLTriangleAll
public import BookPrivateCavityIntegerWheel
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

theorem eventually_bflTriangle_at_sharedIntegerCut {a γ b C : ℝ}
    (ha : 0<a) (hag : a<γ) (hgb : a+γ<2*b)
    (hC : 0≤C) (hbCut : b≤1/10000000000) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : Finset Offer) (stop : TrackingState→Prop)
      (s : TrackingState),
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let x := (N:ℝ)
      let m (i : ℕ) := m₀-3*(i:ℝ)
      let p (i : ℕ) := m i/m₀
      let p₀ := x^(b-1/2)
      let z := x^(-γ)*p₀
      let ξ (i : ℕ) := x^(-a)*z/p i
      let δ (i : ℕ) := C*z/p i
      s.index=0 → ((liveProposals T s.graph).card:ℝ)=m₀*(x-2)/3 →
      (∀ w, ¬stop w → w.index<H → (liveProposals T w.graph).Nonempty →
        w.graph.Nodup ∧ (w.graph.toFinset.card:ℝ)=m w.index ∧
        ∀ e∈w.graph, |((trackingWedges T w.graph e).card:ℝ)-x*((w.graph.toFinset.card:ℝ)/m₀)^2|≤
          δ w.index*(x*((w.graph.toFinset.card:ℝ)/m₀)^2)) →
      trackingHit T ∅ stop
        (fun w => w.index ≤ H ∧ 2*ξ w.index*(x*(p w.index)^2) ≤
          |3*((liveProposals T w.graph).card:ℝ)/(m w.index)-x*(p w.index)^2|) H s ≤ x^(-k) := by
  let ε : ℝ := 1/10000000000
  have hε : 0≤ε := by dsimp [ε]; norm_num
  have hε1 : ε≤1/2 := by dsimp [ε]; norm_num
  have hb : b<1/2 := by linarith only [hbCut]
  have hBase := eventually_bflTriangle_all_indices ha hag hgb hb hC k
  filter_upwards [hBase,eventually_ge_atTop (12:ℕ)] with N hBaseN hN
  intro T stop s
  dsimp only
  intro hs hInit hGood
  let m₀ : ℝ := (N.choose 2:ℝ)
  let H := actualCut ε N
  have hn : (12:ℝ)≤N := by exact_mod_cast hN
  have hx : (1:ℝ)≤N := by linarith
  have hm₀ : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hLower : (N:ℝ)^2/4≤m₀ := by
    dsimp [m₀]
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (show (0:ℝ)≤N by positivity) (show 0≤(N:ℝ)-2 by linarith)]
  have hEdge := integer_cut_log_and_edges hε hε1 hN
  dsimp only at hEdge
  have hm : 3≤m₀-3*(H:ℝ) := by
    refine le_trans ?_ hEdge.1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hn] : (3:ℝ)^2≤N)
  have hP := (integer_cut_polynomial_corridor hε hε1 hN).1
  have hp : (N:ℝ)^(b-1/2)≤(m₀-3*(H:ℝ))/m₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [ε]; linarith only [hbCut])).trans hP
  have hHC : H+1≤N^2 := by
    have h : ((H+1:ℕ):ℝ)≤(N:ℝ)^2 := by
      push_cast
      dsimp [m₀] at hm
      rw [Nat.cast_choose_two] at hm
      nlinarith only [hm,show (0:ℝ)≤N by positivity]
    exact_mod_cast h
  have hlog : Real.log m₀-Real.log (m₀-3*(H:ℝ))≤2*Real.log (N:ℝ) := by
    have h := hEdge.2.2
    change Real.log m₀-Real.log (m₀-3*(H:ℝ))≤(1/2:ℝ)*Real.log (N:ℝ) at h
    linarith only [h,Real.log_nonneg hx]
  exact hBaseN T stop m₀ H s hm₀ hm hLower hp hlog hHC hs hInit hGood

end JSP960.BookPrivateCavity

