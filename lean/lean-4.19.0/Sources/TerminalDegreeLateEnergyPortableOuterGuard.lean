module

public import BookPrivateCavityBFLOuterFamily
@[expose] public section
namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

theorem eventually_bflOuter_portableInteger_relative
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (hy2 : 2≤y) (hyl : y<l.last)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rho : ℕ→Fin N), Set.InjOn rho (bflOuterRoots l.last y) →
      ∀ (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut ε N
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
  let H := eventually_bflOuter_physical_relative M hM w l ht hB hmax y hy hye hy2 hyl hη hηγ hηM q
  filter_upwards [H,eventually_ge_atTop (12:ℕ)] with N HN hN
  intro rho hρ good δ
  dsimp only
  intro hδ hδP hg
  let n := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  have hx : (12:ℝ)≤N := by exact_mod_cast hN
  have hx1 : (1:ℝ)≤N := by linarith
  have hLower : (N:ℝ)^2/4≤m₀ := by
    dsimp [m₀]
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (show (0:ℝ)≤N by positivity) (show 0≤(N:ℝ)-2 by linarith)]
  have hP := (integer_cut_polynomial_corridor hε hε1 hN).1
  have hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hMcut])).trans hP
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

noncomputable def portableOuterChartBad (ε : ℝ) (M N : ℕ) (η : ℝ) (c : List LadderLetter×ℕ)
    (f : Fin 4→Fin N) (z : TrackingState) : Prop :=
  let n := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  let p := (m₀-3*((min z.index n:ℕ):ℝ))/m₀
  ∃ l, OuterChartValid M c.1 c.2 l ∧ Function.Injective f ∧ z.index≤n ∧
    let ref := (N:ℝ)^(bflOuterFree l.last c.2).card*p^(bflOuterEdges l c.2).card
    2*(N:ℝ)^(-η)*ref ≤
      |(bflOuterRootedCopies l c.2 N (f ∘ outerFourLabel l.last c.2) z.graph:ℝ)-ref|

set_option maxHeartbeats 1500000 in
theorem eventually_portable_outerChart_tail
    (M : ℕ) (hM : 3≤M) (c : List LadderLetter×ℕ)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : Fin 4→Fin N) (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
      let K := (N:ℝ)/m₀^2
      0≤δ → δ≤(N:ℝ)^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (portableOuterChartBad ε M N η c f)
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases hC : ∃ l, OuterChartValid M c.1 c.2 l
  · obtain ⟨l,A⟩ := hC
    have H := eventually_bflOuter_portableInteger_relative M hM c.1 l A.run A.bounded A.maximal
      c.2 A.edge A.notEscape A.two A.before hη hηγ hηM hε hε1 hMcut q
    filter_upwards [H] with N HN f good δ
    dsimp only
    intro hδ hPow hGood
    by_cases hI : Function.Injective f
    · let rho := f ∘ outerFourLabel l.last c.2
      have hR : Set.InjOn rho (bflOuterRoots l.last c.2) := fun _ ha _ hb h =>
        outerFourLabel_inj A.two A.before ha hb (hI h)
      have HH := HN rho hR good δ hδ hPow hGood
      refine (trackingHit_mono _ ∅ _ _ _ ?_ _ _).trans HH
      intro z hz
      obtain ⟨d,B,_,hi,hd⟩ := hz
      have hdL : d=l := Option.some.inj (B.run.symm.trans A.run)
      subst d
      exact ⟨hi,hd⟩
    · have hZ : ∀ z, ¬portableOuterChartBad ε M N η c f z := fun _ ⟨_,_,hi,_⟩ => hI hi
      rw [trackingHit_future_impossible _ ∅ _ _ 0 (fun z h => (hZ z h).elim) _ _ (Nat.zero_le _) (hZ _)]
      positivity
  · filter_upwards with N f good δ
    dsimp only
    intro _ _ _
    have hZ : ∀ z, ¬portableOuterChartBad ε M N η c f z := fun _ ⟨d,B,_⟩ => hC ⟨d,B⟩
    rw [trackingHit_future_impossible _ ∅ _ _ 0 (fun z h => (hZ z h).elim) _ _ (Nat.zero_le _) (hZ _)]
    positivity

noncomputable def portableOuterFamilyBad (ε : ℝ) (M N : ℕ) (η : ℝ) (z : TrackingState) : Prop :=
  let n := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  let p := (m₀-3*((min z.index n:ℕ):ℝ))/m₀
  ∃ (w : List LadderLetter) (y : ℕ) (l : LadderState) (rho : ℕ→Fin N), OuterChartValid M w y l ∧
    Set.InjOn rho (bflOuterRoots l.last y) ∧ z.index≤n ∧
    let ref := (N:ℝ)^(bflOuterFree l.last y).card*p^(bflOuterEdges l y).card
    2*(N:ℝ)^(-η)*ref ≤ |(bflOuterRootedCopies l y N rho z.graph:ℝ)-ref|

set_option maxHeartbeats 1400000 in
theorem eventually_portable_outerFamily_tail
    (M : ℕ) (hM : 3≤M)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
      let K := (N:ℝ)/m₀^2
      0≤δ → δ≤(N:ℝ)^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (portableOuterFamilyBad ε M N η)
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  let J := outerChartCatalogue M
  have H := (eventually_all_finset J (p:=fun c N =>
    ∀ (f : Fin 4→Fin N) (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
      let K := (N:ℝ)/m₀^2
      0≤δ → δ≤(N:ℝ)^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (portableOuterChartBad ε M N η c f)
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-(q+5)))).mpr
          (fun c _ => eventually_portable_outerChart_tail M hM c hη hηγ hηM hε hε1 hMcut (q+5))
  filter_upwards [H,eventually_ge_atTop (max 1 J.card)] with N hHN hN good δ
  dsimp only
  intro hδ hδP hGood
  let n := actualCut ε N
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let R := J ×ˢ (Finset.univ : Finset (Fin 4→Fin N))
  let P (a : (List LadderLetter×ℕ)×(Fin 4→Fin N)) := portableOuterChartBad ε M N η a.1 a.2
  have hIncl : ∀ z, portableOuterFamilyBad ε M N η z → ∃ a∈R, P a z := by
    rintro z ⟨w,y,l,rho,A,hρ,hi,hd⟩
    obtain ⟨f,hF,hRep⟩ := outerFourLabel_extend rho A.two A.before hρ
    refine ⟨((w,y),f),Finset.mem_product.mpr ⟨outerChart_mem_catalogue hM A,Finset.mem_univ _⟩,
      l,A,hF,hi,?_⟩
    have hh := outerCopies_congr_roots l z.graph (f ∘ outerFourLabel l.last y) rho hRep
    dsimp only at hd ⊢
    rw [hh]
    exact hd
  refine (trackingHit_mono T ∅ (fun z => ¬good z.index z.graph) _ _ hIncl n s).trans ?_
  refine (trackingHit_union R T ∅ (fun z => ¬good z.index z.graph) P n s).trans ?_
  have hi : (R.card:ℝ)≤(N:ℝ)^5 := by
    have hh : J.card≤N := (le_max_right _ _).trans hN
    have h : R.card≤N^5 := by
      dsimp only [R]
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      rw [show N^5=N^4*N by rfl]
      exact (Nat.mul_le_mul_right (N^4) hh).trans_eq (mul_comm N (N^4))
    exact_mod_cast h
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ ∑ _a ∈ R,(N:ℝ)^(-(q+5)) := Finset.sum_le_sum fun a ha =>
      hHN a.1 (Finset.mem_product.mp ha).1 a.2 good δ hδ hδP hGood
    _ = (R.card:ℝ)*(N:ℝ)^(-(q+5)) := by simp
    _ ≤ (N:ℝ)^5*(N:ℝ)^(-(q+5)) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_add hx]
      congr 1
      push_cast
      ring

#print axioms eventually_portable_outerFamily_tail
end JSP960.BookPrivateCavity
