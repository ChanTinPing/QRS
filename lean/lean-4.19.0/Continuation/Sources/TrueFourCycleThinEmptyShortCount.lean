module

public import TrueFourCycleThinEmptyWheel
public import TrueFourCycleIndependentOffShortTrueRootForkStoppedMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

private def offThinEmptyCodeFocus {N m : ℕ} (a : ℕ) (q : Fin (m+1)→Fin N) : Edge :=
  let U := List.ofFn (fun j=>(q j).val)
  edge (U[0]?.getD 0) ((U[a+1]?).getD (U[1]?.getD 0))

private theorem off_thin_empty_code_focus
    {N a b : ℕ} (q : Fin (a+b+1)→Fin N) (x s y : ℕ) (I L V : List ℕ)
    (hL : L.length=a) (hV : V.length=b) (hYR : (s::V).getLast?=some y)
    (hJoin : (s::L).dropLast++(s::V).reverse=(s::I)++[s])
    (hLine : List.ofFn (fun j=>(q j).val)=x::s::I) :
    offThinEmptyCodeFocus a q=edge x y := by
  unfold offThinEmptyCodeFocus
  rw [hLine]
  have hCursor := off_thin_joined_rim_centre s s y L V hYR
  rw [hL,hJoin] at hCursor
  have hCode (i : ℕ) : (x::s::I)[i+1]?=(s::I)[i]? := rfl
  dsimp only
  rw [hCode]
  change edge x (((s::I)[a]?).getD s)=edge x y
  have hm : a≤(s::I).length := by
    have h := congrArg List.length hJoin
    simp only [List.length_append,List.length_dropLast,List.length_reverse,List.length_cons,
      List.length_singleton,List.length_nil,hL,hV] at h
    rw [List.length_cons]
    omega
  rcases lt_or_eq_of_le hm with h|h
  · rw [List.getElem?_append_left h] at hCursor
    rw [hCursor,Option.getD_some]
  · have hs : s=y := by
      rw [List.getElem?_append_right h.ge,h,Nat.sub_self] at hCursor
      exact Option.some.inj hCursor
    rw [List.getElem?_eq_none h.ge,Option.getD_none,hs]

private def offThinEmptyCodeOffers {N m : ℕ} (a : ℕ) (G : Graph) (q : Fin (m+1)→Fin N) :
    Finset Offer :=
  edgeHitChoices (liveProposals (physicalCompleteOffers N) G) (offThinEmptyCodeFocus a q)

/-- A marked occurrence injects into its compact wheel and one
actual incident offer, including the possibility that the meeting
falls on the final repeated position. -/
theorem off_thin_empty_short_live_bank_card
    (N d a b : ℕ) (G : Graph) (base : Offer) (old : Bool)
    (hG : G.Sublist (physicalCompleteGraph N)) (R : ℝ) (hR : 0≤R)
    (hRow : ∀ e∈G.toFinset,((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ)≤R) :
    ((offThinEmptyCell N d a b G base old).card:ℝ) ≤
      R*(∑ q∈offShortAliasFixedLiveWheelBank N (a+b) false,
        hostSeedIndicator (offShortAliasFixedSeed N (a+b) false q) G) := by
  let U := offThinEmptyCell N d a b G base old
  let K := (offShortAliasFixedLiveWheelBank N (a+b) false).filter
    (fun q=>offShortAliasFixedSeed N (a+b) false q⊆G.toFinset)
  let C (q : Fin (a+b+1)→Fin N) := offThinEmptyCodeOffers a G q
  let P (z : U) (q : Fin (a+b+1)→Fin N) : Prop :=
    q∈K ∧ z.val.2.2∈C q ∧ ∃ (x s y : ℕ) (L V I : List ℕ),
      z.val.1=edge x s ∧ L.length=a ∧ V.length=b ∧
      (s::L).getLast?=some y ∧ (s::V).getLast?=some y ∧
      OffShortAliasRimTrace x s L z.val.2.1.1 ∧ OffShortAliasRimTrace x s V z.val.2.1.2 ∧
      (s::L).dropLast++(s::V).reverse=(s::I)++[s] ∧ List.ofFn (fun j=>(q j).val)=x::s::I
  have hP (z : U) : ∃ q,P z q := by
    obtain ⟨x,s,y,L,V,I,q,hE,hL,hV,hYL,hYR,hWL,hWR,hJoin,hLive,hInc,hK,hLine,hSeed⟩ :=
      off_thin_empty_native_live_wheel N d a b G base old hG z.val z.property
    have hFace : offThinEmptyCodeFocus a q=edge x y :=
      off_thin_empty_code_focus q x s y I L V hL hV hYR hJoin hLine
    have hType : z.val.2.2∈C q := by
      unfold C offThinEmptyCodeOffers
      rw [hFace]
      exact Finset.mem_filter.mpr ⟨hLive,hInc⟩
    exact ⟨q,Finset.mem_filter.mpr ⟨hK,hSeed⟩,hType,x,s,y,L,V,I,hE,hL,hV,hYL,hYR,hWL,hWR,hJoin,hLine⟩
  let F (z : U) : Σ q : ↥K, ↥(C q.val) :=
    ⟨⟨(hP z).choose,(hP z).choose_spec.1⟩,⟨z.val.2.2,(hP z).choose_spec.2.1⟩⟩
  have hInj : Function.Injective F := by
    intro z z' hEq
    have qEq : (hP z).choose=(hP z').choose :=
      congrArg (fun p : (Σ q : ↥K, ↥(C q.val))=>p.1.val) hEq
    have hτ : z.val.2.2=z'.val.2.2 :=
      congrArg (fun p : (Σ q : ↥K, ↥(C q.val))=>p.2.val) hEq
    obtain ⟨x,s,y,L,V,I,hE,hL,hV,hYL,hYR,hWL,hWR,hJoin,hLine⟩ := (hP z).choose_spec.2.2
    obtain ⟨x',s',y',L',V',I',hE',hL',hV',hYL',hYR',hWL',hWR',hJoin',hLine'⟩ := (hP z').choose_spec.2.2
    rw [qEq,hLine'] at hLine
    obtain ⟨hx,hrest⟩ := List.cons.inj hLine
    obtain ⟨hs,hI⟩ := List.cons.inj hrest
    subst x'; subst s'; subst I'
    obtain ⟨hl,hr⟩ := off_thin_joined_arm_split_unique _ _ _ _ _ _ _ _
      (hL.trans hL'.symm) hYL hYL' hYR hYR' (hJoin.trans hJoin'.symm)
    subst L'; subst V'
    exact Subtype.ext (Prod.ext (hE.trans hE'.symm) (Prod.ext
      (Prod.ext (off_thin_words_unique_from_rim _ _ _ _ _ hWL hWL')
        (off_thin_words_unique_from_rim _ _ _ _ _ hWR hWR')) hτ))
  have hCount : U.card≤∑ q : ↥K,(C q.val).card := by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_injective F hInj
  have hCount' : (U.card:ℝ)≤∑ q : ↥K,((C q.val).card:ℝ) := by exact_mod_cast hCount
  have hMass : (∑ q∈offShortAliasFixedLiveWheelBank N (a+b) false,
      hostSeedIndicator (offShortAliasFixedSeed N (a+b) false q) G)=(K.card:ℝ) := by
    unfold K
    simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    simp [hostSeedIndicator, Finset.subset_iff]
  refine hCount'.trans ?_
  rw [hMass]
  have hLocal (q : ↥K) : ((C q.val).card:ℝ)≤R := by
    by_cases hz : (C q.val).Nonempty
    · obtain ⟨τ,hτ⟩ := hz
      obtain ⟨hLive,hEdge⟩ := Finset.mem_filter.mp hτ
      have hi := (eligible_iff_edges.mp (Finset.mem_filter.mp hLive).2) _ hEdge
      exact hRow _ (List.mem_toFinset.mpr hi)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hz,Finset.card_empty,Nat.cast_zero]
      exact hR
  calc
    _ ≤ ∑ _q : ↥K,R := Finset.sum_le_sum (fun q _=>hLocal q)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem off_thin_empty_short_stopped_card (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d : ℕ,∀ (base : Offer) (old : Bool),
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>((offThinEmptyCell N d a b G base old).card:ℝ)) i 0 (physicalCompleteGraph N)≤
        4*((N:ℝ)*h^(1+a+b)) := by
  filter_upwards [off_short_alias_actual_fixed_wheel_width (a+b),off_short_release_actual_harmonic_grid,
    eventually_ge_atTop (12:ℕ)] with N hWidth hGrid hN
  intro i hi d base old h
  have hh : 0≤h := by unfold h wheelCutDensity; positivity
  have hA : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hDecay : (N:ℝ)^(-offDeepA)≤1 := by
    rw [←Real.one_rpow (-offDeepA)]
    apply Real.rpow_le_rpow_of_nonpos (by norm_num) hA
    norm_num [offDeepA]
  let K (G : Graph) := ∑ q∈offShortAliasFixedLiveWheelBank N (a+b) false,
    hostSeedIndicator (offShortAliasFixedSeed N (a+b) false q) G
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>2*h*K G) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hGood : offShortReleaseGood N i G := by simpa only [Nat.zero_add] using hg
    refine off_thin_empty_short_live_bank_card N d a b G base old hGood.2.2 (2*h) (by positivity) ?_
    intro e he
    have H := (off_short_alias_actual_wheel_corridor N hN hGrid.1 i G hGood).2.2.2.2
      e (List.mem_toFinset.mp he) |>.2
    have hEq : edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e =
        trackingWedges (physicalCompleteOffers N) G e := by
      ext τ
      simp [edgeHitChoices,liveProposals,trackingWedges,mem_offerEdges,and_assoc]
    have hm₀ : 0<lowerCommonM₀ N := by linarith only [hGrid.1,Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps N)]
    have hNorm : h=((N:ℝ)/(lowerCommonM₀ N)^2)*(lowerCommonM₀ N-3*(i:ℝ))^2 := by
      unfold h wheelCutDensity wheelCutMass
      field_simp [hm₀.ne']
    rw [hEq]
    rw [←hNorm] at H
    exact H.trans (by gcongr; linarith)
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hWidth i hi false) (by positivity)).trans_eq ?_
    rw [show 1+a+b=a+b+1 by omega,pow_succ]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
