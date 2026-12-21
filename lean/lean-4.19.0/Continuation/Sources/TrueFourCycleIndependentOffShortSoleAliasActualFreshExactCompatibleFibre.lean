module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshBackwardKeyInjective
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The exact native compatible positive-pair list: one real
pivot, its own unmarked ordered port, and one actual backwards
word, subject to the full label compatibility test. -/
def offShortFreshActualCompatibleWordFibre
    (N d k a b L : ℕ) (G : Graph) (base : Offer) (shared : Bool) (e : CutEdge G) :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(Finset.mem_filter.mp h).2
  (Finset.univ : Finset (CutEdge G)).sigma fun f=>
    (offShortFreshActualPortsAtPivot N d L a b G base shared f).sigma fun p=>
      let S : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
      (offShortTrueBackToRoot hw e k S).filter (fun R=>∀ j,¬offFreshActualBadLabelAt S R j)

def offShortFreshActualCompatibleGraft
    {N d k a b L : ℕ} {G : Graph} {base : Offer} {shared : Bool} {e : CutEdge G}
    (r : offShortFreshActualCompatibleWordFibre N d k a b L G base shared e) :
    DegreeGateWord×DegreeGateWord :=
  let P := offShortOldForwardFromBack r.val.1 r.val.2.2
  (P++r.val.2.1.2.1,P++r.val.2.1.2.2)

/-- Exact original ordered positive keys ↔ real local port and
one clean native backwards word. The equality is literal and
preserves multiplicity before any clock weight is inserted. -/
theorem off_short_fresh_actual_positive_key_card_eq (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,offShortReleaseGood N i G→
    ∀ (d B a b k : ℕ) (base : Offer) (shared : Bool) (e : CutEdge G),
      B≤k → k+1+a+b≤offShortReleaseCutoff L N → offShortReleaseCutoff L N<d →
      (offShortFreshActualFixedRootKeys N d k a b L B G base shared e).card =
        (offShortFreshActualCompatibleWordFibre N d k a b L G base shared e).card := by
  filter_upwards [off_short_actual_fresh_reverse_good_key L] with N hReverse
  intro i hi G hg d B a b k base shared e hB hJ hd
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(Finset.mem_filter.mp h).2
  let A := offShortFreshActualCompatibleWordFibre N d k a b L G base shared e
  let K := offShortFreshActualFixedRootKeys N d k a b L B G base shared e
  have hMember (r : A) : offShortFreshActualCompatibleGraft r∈K := by
    obtain ⟨_,hP⟩ := Finset.mem_sigma.mp r.property
    obtain ⟨hp,hR⟩ := Finset.mem_sigma.mp hP
    obtain ⟨hR,hClean⟩ := Finset.mem_filter.mp hR
    have heq := (Finset.mem_filter.mp hp).2
    let f := r.val.1
    let w := r.val.2.1.2.1
    let v := r.val.2.1.2.2
    have hp' : (f.val,(w,v))∈offShortFreshActualPortsAtPivot N d L a b G base shared f := by
      rcases r.val.2.1 with ⟨a,⟨b,c⟩⟩
      simpa only [f,w,v,←heq] using hp
    exact hReverse i hi G hg d B a b k base shared e f w v hJ hd hB hp' r.val.2.2 hR hClean
  let Φ (r : A) : K := ⟨offShortFreshActualCompatibleGraft r,hMember r⟩
  have hInj : Function.Injective Φ := by
    intro r r' he
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp r.property
    obtain ⟨hw₁,hb₁⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_,hp'⟩ := Finset.mem_sigma.mp r'.property
    obtain ⟨hw₂,hb₂⟩ := Finset.mem_sigma.mp hp'
    have hb := (Finset.mem_filter.mp hb₁).1
    have hb' := (Finset.mem_filter.mp hb₂).1
    let f := r.val.1
    let f' := r'.val.1
    let R := r.val.2.2
    let R' := r'.val.2.2
    let P := offShortOldForwardFromBack f R
    let P' := offShortOldForwardFromBack f' R'
    have hP : P.length=k := (off_short_actual_back_raw_length R f).trans
      (off_short_true_back_to_root_legal hw e k _ R hb).1
    have hP' : P'.length=k := (off_short_actual_back_raw_length R' f').trans
      (off_short_true_back_to_root_legal hw e k _ R' hb').1
    have hLeft : P++r.val.2.1.2.1=P'++r'.val.2.1.2.1 :=
      congrArg (fun z : K=>z.val.1) he
    have hRight : P++r.val.2.1.2.2=P'++r'.val.2.1.2.2 :=
      congrArg (fun z : K=>z.val.2) he
    have hEq : P=P' := by
      have hh := congrArg (List.take k) hLeft
      rw [←hP,List.take_left,hP,←hP',List.take_left] at hh
      exact hh
    obtain ⟨hF,hR⟩ := off_short_actual_back_raw_recovery hw e _ _ k R R' hb hb' hEq
    rw [hEq] at hLeft hRight
    have hLL := List.append_cancel_left hLeft
    have hRR := List.append_cancel_left hRight
    have hPort : r.val.2.1=r'.val.2.1 := Prod.ext
      (((Finset.mem_filter.mp hw₁).2).trans
        ((congrArg (fun u : CutEdge G=>u.val) hF).trans ((Finset.mem_filter.mp hw₂).2).symm))
      (Prod.ext hLL hRR)
    apply Subtype.ext
    exact Sigma.ext hF (heq_of_eq (Sigma.ext hPort (heq_of_eq hR)))
  have hSurj : Function.Surjective Φ := by
    intro w
    obtain ⟨z,hz,hW⟩ := Finset.mem_image.mp w.property
    obtain ⟨hZ,he⟩ := Finset.mem_filter.mp hz
    have hSort : ∀ f : CutEdge G,f.val.1≤f.val.2 := fun f=>
      (physicalCompleteGraph_labels N (hg.2.2.subset (List.mem_toFinset.mp f.property))).1.le
    obtain ⟨e',f,W,V,D,he',hPort,hLen,hChain,hClean,hL,hR⟩ :=
      off_short_fresh_actual_forward_key N d k a b L B G base shared hg.2.2 hSort hd z hZ
    have hE : e'=e := Subtype.ext (he'.trans he)
    subst e'
    let S : OffFreshBackwardState G := (f,offNativePairFootprint f.val W V)
    let R := D.map OffNativeTrunkStep.move
    have hm := off_short_true_back_to_root_mem hw e R S
      (off_native_decorated_moves_legal hw D S e hChain)
      (off_short_decorated_moves_endpoint hw D S e hChain)
    have hBk : R∈offShortTrueBackToRoot hw e k S := by simpa [R,hLen] using hm
    let r : A := ⟨⟨f,⟨(f.val,(W,V)),R⟩⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hPort,rfl⟩,Finset.mem_filter.mpr ⟨hBk,hClean⟩⟩⟩⟩
    refine ⟨r,Subtype.ext ?_⟩
    change (offShortOldForwardFromBack f R++W,offShortOldForwardFromBack f R++V)=w.val
    rw [off_short_old_back_recovers_forward hw D f e hChain,←hL,←hR]
    exact hW
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective Φ ⟨hInj,hSurj⟩)).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
