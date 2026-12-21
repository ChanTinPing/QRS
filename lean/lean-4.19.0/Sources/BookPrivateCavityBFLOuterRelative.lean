module

public import BookPrivateCavityBFLOuterEventually
public import BookPrivateCavityBFLOuterInitialDeficit
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

theorem eventually_bflOuter_physical_relative
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (hy2 : 2≤y) (hyl : y<l.last)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rho : ℕ→Fin N), Set.InjOn rho (bflOuterRoots l.last y) →
      ∀ (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (m₀ δ : ℝ),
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
      x^2/4≤m₀ → n+1≤N^2 → 0≤δ → δ≤x^(-γ) → x^(-(1/2:ℝ)+1/(M:ℝ))≤p n →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph)
        (fun z => z.index≤n ∧ 2*x^(-η)*ref z≤|count z-ref z|) n s ≤ x^(-q) := by
  have hη1 : η<1 := by
    refine hηM.trans_le ?_
    have h : (3:ℝ)≤M := by exact_mod_cast hM
    apply (div_le_iff₀ (by positivity : 0<12*(M:ℝ))).mpr
    linarith
  let h := (bflOuterFree l.last y).card
  have H := eventually_bflOuter_physical_tail M hM w l ht hB hmax y hy hye hy2 hyl hη hηγ hηM q
  filter_upwards [H,eventually_outer_initial_deficit h hη1,eventually_ge_atTop (1:ℕ)] with
    N HN hDef hN
  intro rho hρ T good n m₀ δ
  dsimp only
  intro hm₀ hn hδ hδP hp hg
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
  let p (i : ℕ) := m i/m₀
  let k := (bflOuterEdges l y).card
  let U := x^h
  let ref (z : TrackingState) := U*(p z.index)^k
  let count (z : TrackingState) := (bflOuterRootedCopies l y N rho z.graph:ℝ)
  let score (z : TrackingState) := count z/(p z.index)^k
  have hG := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) ht).1
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hm : 0<m₀ := (show 0<x^2/4 by positivity).trans_le hm₀
  have hP : 0<p n := (Real.rpow_pos_of_pos hx _).trans_le hp
  have hPall (i : ℕ) : 0<p i := by
    refine hP.trans_le (div_le_div_of_nonneg_right ?_ hm.le)
    have hh : ((min i n:ℕ):ℝ)≤n := by exact_mod_cast min_le_right i n
    dsimp [m]
    rw [min_self]
    linarith only [hh]
  have hD : |score s-U|≤U*x^(-η) := by
    have hOne : (p s.index)^k=1 := by simp [p,m,s,physicalCompleteTrackingState,hm.ne']
    unfold score count
    rw [hOne,div_one]
    change |(bflOuterRootedCopies l y N rho (physicalCompleteGraph N):ℝ)-U|≤U*x^(-η)
    rw [outerCopies_complete_count l hG y N rho hy2 hyl hρ]
    exact hDef
  have hInc : ∀ z, z.index≤n ∧ 2*x^(-η)*ref z≤|count z-ref z| →
      z.index≤n ∧ U*x^(-η)≤|score z-score s| := by
    rintro z ⟨hz,h⟩
    refine ⟨hz,?_⟩
    have ht0 : 0<(p z.index)^k := pow_pos (hPall _) _
    have hA : count z-ref z = (p z.index)^k*(score z-U) := by
      unfold score ref
      field_simp [ht0.ne']
    rw [hA,abs_mul,abs_of_pos ht0] at h
    have hAA : 2*x^(-η)*ref z=(p z.index)^k*(2*(U*x^(-η))) := by unfold ref; ring
    rw [hAA] at h
    have hrel := le_of_mul_le_mul_left h ht0
    have hh : |score z-U|≤|score z-score s|+|score s-U| := by
      rw [show score z-U=(score z-score s)+(score s-U) by ring]
      exact abs_add_le _ _
    linarith only [hrel,hh,hD]
  exact (trackingHit_mono T ∅ (fun z => ¬good z.index z.graph) _ _ hInc n s).trans
    (HN rho hρ T good n m₀ δ hm₀ hn hδ hδP hp hg)

end JSP960.BookPrivateCavity

