module

public import BookPrivateCavityBFLOuterChart
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

noncomputable def outerFamilyBad (M N : ℕ) (η : ℝ) (z : TrackingState) : Prop :=
  let n := actualCut (1/10000000000:ℝ) N
  let m₀ := (N.choose 2:ℝ)
  let p := (m₀-3*((min z.index n:ℕ):ℝ))/m₀
  ∃ (w : List LadderLetter) (y : ℕ) (l : LadderState) (rho : ℕ→Fin N), OuterChartValid M w y l ∧
    Set.InjOn rho (bflOuterRoots l.last y) ∧ z.index≤n ∧
    let ref := (N:ℝ)^(bflOuterFree l.last y).card*p^(bflOuterEdges l y).card
    2*(N:ℝ)^(-η)*ref ≤ |(bflOuterRootedCopies l y N rho z.graph:ℝ)-ref|

set_option maxHeartbeats 1400000 in
theorem eventually_outerFamily_tail
    (M : ℕ) (hM : 3≤M)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    (hMcut : 1/(M:ℝ)≤1/10000000000) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let K := (N:ℝ)/m₀^2
      0≤δ → δ≤(N:ℝ)^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (outerFamilyBad M N η)
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  let J := outerChartCatalogue M
  have H := (eventually_all_finset J (p:=fun c N =>
    ∀ (f : Fin 4→Fin N) (good : ℕ→Graph→Prop) (δ : ℝ),
      let T := physicalCompleteOffers N
      let n := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let K := (N:ℝ)/m₀^2
      0≤δ → δ≤(N:ℝ)^(-γ) →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (outerChartBad M N η c f)
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-(q+5)))).mpr
          (fun c _ => eventually_outerChart_tail M hM c hη hηγ hηM hMcut (q+5))
  filter_upwards [H,eventually_ge_atTop (max 1 J.card)] with N hHN hN good δ
  dsimp only
  intro hδ hδP hGood
  let n := actualCut (1/10000000000:ℝ) N
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let R := J ×ˢ (Finset.univ : Finset (Fin 4→Fin N))
  let P (a : (List LadderLetter×ℕ)×(Fin 4→Fin N)) := outerChartBad M N η a.1 a.2
  have hIncl : ∀ z, outerFamilyBad M N η z → ∃ a∈R, P a z := by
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

end JSP960.BookPrivateCavity

