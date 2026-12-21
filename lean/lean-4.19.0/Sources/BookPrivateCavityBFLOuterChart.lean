module

public import BookPrivateCavityBFLOuterSharedCut
public import RemovalTerminalLawEarlyTrackingBFLRoleCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

def outerFourLabel (_last y : ℕ) (i : ℕ) : Fin 4 :=
  if i=0 then 0 else if i=1 then 1 else if i=y then 2 else 3

theorem outerFourLabel_inj {last y : ℕ} (hy : 2≤y) (hyl : y<last) :
    Set.InjOn (outerFourLabel last y) (bflOuterRoots last y) := by
  intro a ha b hb h
  change a∈bflOuterRoots last y at ha
  change b∈bflOuterRoots last y at hb
  simp only [bflOuterRoots,Finset.mem_insert,Finset.mem_singleton] at ha hb
  have h0 : last≠0 := by omega
  have h1 : last≠1 := by omega
  have hL : last≠y := by omega
  have hy0 : y≠0 := by omega
  have hy1 : y≠1 := by omega
  have hv := congrArg Fin.val h
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    rw [ha,hb] at hv ⊢ <;>
    simp [outerFourLabel,h0,h1,hL,hy0,hy1] at hv ⊢

theorem outerFourLabel_extend {N last y : ℕ} (rho : ℕ→Fin N) (hy : 2≤y) (hyl : y<last)
    (hρ : Set.InjOn rho (bflOuterRoots last y)) :
    ∃ f : Fin 4→Fin N, Function.Injective f ∧
      ∀ i∈bflOuterRoots last y, f (outerFourLabel last y i)=rho i := by
  let e : Fin 4→ℕ := ![0,1,y,last]
  have hE (i : Fin 4) : e i ∈ bflOuterRoots last y := by
    fin_cases i <;> simp [e,bflOuterRoots]
  have hInv (i : Fin 4) : outerFourLabel last y (e i) = i := by
    fin_cases i <;> simp [e,outerFourLabel,show last≠0 by omega,show last≠1 by omega,
      show last≠y by omega,show y≠0 by omega,show y≠1 by omega]
  refine ⟨rho ∘ e,fun i j h => ?_,?_⟩
  · have hh := hρ (hE i) (hE j) h
    rw [←hInv i,←hInv j,hh]
  · intro i hi
    have hh := outerFourLabel_inj hy hyl (hE (outerFourLabel last y i)) hi (hInv _)
    exact congrArg rho hh

theorem outerCopies_congr_roots {N y : ℕ} (l : LadderState) (g : Graph)
    (r₁ r₂ : ℕ→Fin N) (he : ∀ i∈bflOuterRoots l.last y, r₁ i=r₂ i) :
    bflOuterRootedCopies l y N r₁ g=bflOuterRootedCopies l y N r₂ g := by
  classical
  unfold bflOuterRootedCopies
  congr 1
  ext f
  rw [bflOuter_live_mem_iff,bflOuter_live_mem_iff]
  constructor <;> rintro ⟨hI,hR,hT⟩ <;> refine ⟨hI,?_,hT⟩
  · intro i hi h
    rw [←he i h]
    exact hR i hi h
  · intro i hi h
    rw [he i h]
    exact hR i hi h

structure OuterChartValid (M : ℕ) (w : List LadderLetter) (y : ℕ) (l : LadderState) : Prop where
  run : ladderRun emptyLadder w=some l
  bounded : BFLBoundedWord M w
  maximal : bflOuterMaximal M w
  edge : (y,l.last)∈l.edges
  notEscape : w[y-1]?≠some .escape
  before : y<l.last
  two : 2≤y

noncomputable def outerChartCatalogue (M : ℕ) : Finset (List LadderLetter×ℕ) :=
  (bflWordBall (3*M-1)) ×ˢ Finset.range (3*M+2)

theorem outerChart_mem_catalogue {M : ℕ} (hM : 3≤M) {w : List LadderLetter} {y : ℕ} {l : LadderState}
    (A : OuterChartValid M w y l) : (w,y)∈outerChartCatalogue M := by
  have hLen := BFLBoundedWord_length_le M hM A.bounded
  have hl := (ladder_count_exponents l w A.run).1
  have hy := A.before
  exact Finset.mem_product.mpr ⟨(mem_bflWordBall _ _).mpr hLen,Finset.mem_range.mpr (by omega)⟩

noncomputable def outerChartBad (M N : ℕ) (η : ℝ) (c : List LadderLetter×ℕ)
    (f : Fin 4→Fin N) (z : TrackingState) : Prop :=
  let n := actualCut (1/10000000000:ℝ) N
  let m₀ := (N.choose 2:ℝ)
  let p := (m₀-3*((min z.index n:ℕ):ℝ))/m₀
  ∃ l, OuterChartValid M c.1 c.2 l ∧ Function.Injective f ∧ z.index≤n ∧
    let ref := (N:ℝ)^(bflOuterFree l.last c.2).card*p^(bflOuterEdges l c.2).card
    2*(N:ℝ)^(-η)*ref ≤
      |(bflOuterRootedCopies l c.2 N (f ∘ outerFourLabel l.last c.2) z.graph:ℝ)-ref|

set_option maxHeartbeats 1500000 in
theorem eventually_outerChart_tail
    (M : ℕ) (hM : 3≤M) (c : List LadderLetter×ℕ)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    (hMcut : 1/(M:ℝ)≤1/10000000000) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : Fin 4→Fin N) (good : ℕ→Graph→Prop) (δ : ℝ),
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
        n (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases hC : ∃ l, OuterChartValid M c.1 c.2 l
  · obtain ⟨l,A⟩ := hC
    have H := eventually_bflOuter_sharedInteger_relative M hM c.1 l A.run A.bounded A.maximal
      c.2 A.edge A.notEscape A.two A.before hη hηγ hηM hMcut q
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
    · have hZ : ∀ z, ¬outerChartBad M N η c f z := fun _ ⟨_,_,hi,_⟩ => hI hi
      rw [trackingHit_future_impossible _ ∅ _ _ 0 (fun z h => (hZ z h).elim) _ _ (Nat.zero_le _) (hZ _)]
      positivity
  · filter_upwards with N f good δ
    dsimp only
    intro _ _ _
    have hZ : ∀ z, ¬outerChartBad M N η c f z := fun _ ⟨d,B,_⟩ => hC ⟨d,B⟩
    rw [trackingHit_future_impossible _ ∅ _ _ 0 (fun z h => (hZ z h).elim) _ _ (Nat.zero_le _) (hZ _)]
    positivity

end JSP960.BookPrivateCavity

