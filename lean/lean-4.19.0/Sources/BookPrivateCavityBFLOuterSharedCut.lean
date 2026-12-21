module

public import BookPrivateCavityBFLOuterRelative
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

theorem eventually_bflOuter_sharedInteger_relative
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (hy2 : 2≤y) (hyl : y<l.last)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    (hMcut : 1/(M:ℝ)≤1/10000000000) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rho : ℕ→Fin N), Set.InjOn rho (bflOuterRoots l.last y) →
      ∀ (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let x := (N:ℝ)
      let s := physicalCompleteTrackingState N
      let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
      let p (i : ℕ) := m i/m₀
      let k := (bflOuterEdges l y).card
      let h := (bflOuterFree l.last y).card
      let U := x^h
      let K := x/m₀^2
      let ref (z : TrackingState) := U*(p z.index)^k
      let count (z : TrackingState) := (bflOuterRootedCopies l y N rho z.graph:ℝ)
      0≤δ → δ≤x^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph)
        (fun z => z.index≤n ∧ 2*x^(-η)*ref z≤|count z-ref z|) n s ≤ x^(-q) := by
  let ε : ℝ := 1/10000000000
  let H := eventually_bflOuter_physical_relative M hM w l ht hB hmax y hy hye hy2 hyl hη hηγ hηM q
  filter_upwards [H,eventually_ge_atTop (12:ℕ)] with N HN hN
  intro rho hρ good δ
  dsimp only
  intro hδ hδP hg
  let n := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  have hx : (12:ℝ)≤N := by exact_mod_cast hN
  have hx1 : (1:ℝ)≤N := by linarith
  have hε : 0≤ε := by dsimp [ε]; norm_num
  have hε1 : ε≤1/2 := by dsimp [ε]; norm_num
  have hLower : (N:ℝ)^2/4≤m₀ := by
    dsimp [m₀]
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (show (0:ℝ)≤N by positivity) (show 0≤(N:ℝ)-2 by linarith)]
  have hP := (integer_cut_polynomial_corridor hε hε1 hN).1
  have hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [ε]; linarith only [hMcut])).trans hP
  have hm : 3≤m₀-3*(n:ℝ) := by
    refine le_trans ?_ (integer_cut_log_and_edges hε hε1 hN).1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hx] : (3:ℝ)^2≤N)
  have hn : n+1≤N^2 := by
    have hh : ((n+1:ℕ):ℝ)≤(N:ℝ)^2 := by
      push_cast
      dsimp [m₀] at hm
      rw [Nat.cast_choose_two] at hm
      nlinarith only [hm,show (0:ℝ)≤N by positivity]
    exact_mod_cast hh
  exact HN rho hρ (physicalCompleteOffers N) good n m₀ δ hLower hn hδ hδP
    (by simpa only [min_self] using hp) hg

end JSP960.BookPrivateCavity

