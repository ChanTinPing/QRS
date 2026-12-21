module

public import TrueFourCycleDirectMixedActualUpper
public import TrueFourCycleDirectDirtyChordRate
public import TrueFourCycleDirectClipChord
public import TrueFourCycleInducedTracker
public import TrueFourCycleNativeTetraNamedSeed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Real all-off native suffix at the original accepted integer cut. -/
def nativeDirectOffRoster (n : ℕ) (seen : Finset ℕ) (h : PrefixTrace (lowerCommonSteps n)) : List Offer :=
  nativeAllInternalOff
    (suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h)) seen

theorem native_direct_seed_sparse (S seen : Finset ℕ) : S⊆seen → S.card≤seen.card :=
  Finset.card_le_card

private theorem direct_dirty_series_cast (n m : ℕ) (q D η : ℝ) :
    ((1+2*D)^76*q^(m+3)*((2*n*27^19*(m+2)^19*2^22:ℕ):ℝ))*
      (((m+2:ℕ):ℝ)^22*((22:ℕ).factorial:ℝ)*Real.exp 1*
        Real.exp (Real.exp 1*(((27^3*n*3:ℕ):ℝ)*q^2*((114:ℝ)*((1+η)^2*timeBudget D))))) =
    directDirtySeries n q D η m := by
  unfold directDirtySeries
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_right_comm ((27:ℝ)^3) (n:ℝ) 3]
  simp only [mul_assoc]

set_option maxHeartbeats 520000 in
/-- This is the first-extra charge on the original prefix, stratified
by the exact positive induced seed. No division by a good host event.
Use the identical formula with repeated roots and time 0 for clipping. -/
theorem eventually_native_direct_dirty_prefix
    : ∀ᶠ n : ℕ in atTop,∀ (seen : Finset ℕ) (S : Finset Edge)
      (_hSeen : seen.card≤4) (_hS : S⊆tetraNamedSeed seen) (_hPos : 3≤S.card)
      (edgeAt : Fin 3→Edge) (_hEdge : ∀ j,edgeAt j∈S) (s : ℝ),
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let η := 3*(n:ℝ)^(-nativeC4CutA/4)
      let G := physicalCompleteGraph n
      let T := physicalCompleteOffers n
      let H := lowerCommonSteps n
      let δ := (n:ℝ)^(-nativeC4CutA)
      let q := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n) δ (lowerCommonEll n)
      let os := nativeDirectOffRoster n seen
      let A (h : PrefixTrace H) : Set (OfferType (os h)×Fin 1→ℝ) :=
        {x | traceGood (nativeC4Strong n) 0 G h ∧
          within seen (host G h).toFinset=S ∧
          ∃ (hinit : ∀ T∈os h,Eligible (host G h) T) (E : Fin 3→HostEdge (host G h)),
            (∀ j,(E j).val=edgeAt j) ∧
            (fun u : OfferType (os h)=>x (u,0))∈
              directMixedOffDirt (L:=k) hinit E s S seen k}
      mixedClockMass (prefixLaw T H G) (fun _=>PriorityClockLaw.clockMeasure clockMeasure) A≤
        directDirtySeries n q D η S.card := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_direct_all_off_calibrated.{0},eventually_canonical_native_C4_handoff,
    eventually_shared_c4_padded_corridor δ native_c4_cut_a_pos hδ,
    eventually_native_c4_base_data,native_terminal_integer_bounds,
    hδ,eventually_ge_atTop (12:ℕ)] with n hCal hPhys hCorr hBase hNum hδn hn
  intro seen S hSeen hS hPos edgeAt hEdge s k D η G T H Δ q os A
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm₁,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hm₁
  have hTrack := shared_c4_induced_tracker_all_caps (nativeTerminalWidth n) T G (nativeC4Base n) hBase hm
  have hCanon : ∀ e∈G.toFinset,e.1<e.2 := fun e he=>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨hD,_,_,_,_,_,_,hW,_,_⟩ := hNum
  obtain ⟨hSmall,_,_⟩ := hCorr (nativeTerminalWidth n) hW
  have hK : S.card≤6 := by
    have hLe := Finset.card_le_card hS
    have h := twice_tetraNamedSeed_card seen
    interval_cases hm : seen.card <;> omega
  have hSparse U : (within U S).card≤2*U.card :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (tetraNamedSeed_sparse seen hSeen U)
  have hH : S.card+1+2*(38*(3*k)+1)≤nativeTerminalWidth n := by
    unfold nativeTerminalWidth
    change S.card+1+2*(38*(3*k)+1)≤44+12160*k
    omega
  have hEnd (h : PrefixTrace H) (hg : traceGood (nativeC4Strong n) 0 G h) :
      NativeTerminalEndpoint n nativeC4CutA T (host G h) := by
    have hF : nativeC4Strong n H (host G h) :=
      by simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hg
    exact (hPhys _ hF.1.1.1 hF.1.2 (native_c4_wheels_restrict hF.1.1.2)).1
  have hPrice := three_gate_stopped_annealed T G (nativeC4Strong n) H
    (nativeTerminalWidth n) hn₀ hm hδn.1 (by unfold lowerCommonEll; positivity)
    hTrack hCanon hSmall S seen k k n hH (by omega) os A s (H:=D) (eta:=η) (zero_lt_one.trans_le hD) (by dsimp [η]; positivity)
    (by omega) hSparse (by omega) (by
      intro h hh x hx
      obtain ⟨hg,hExact,hinit,E,hE,hGate,hExtra⟩ := hx
      obtain ⟨hI,_hUnit,hRaw⟩ := hGate
      have hV : ∀ F∈os h,¬faceVerts F⊆seen := fun F hF=>
        of_decide_eq_true (List.mem_filter.mp hF).2
      have hEnabled := all_internal_off_enabled (os h) S seen (by
        intro u hu
        rw [←hExact] at hu
        exact (Finset.mem_filter.mp hu).2) hV
      have hRoot (j : Fin 3) : (E j).val∈S := hE j ▸ hEdge j
      have hCover (j : Fin 3) : coversFocus seen ({(E j).val}:Finset Edge) := by
        have hEnd := mem_tetraNamedSeed.mp (hS (hRoot j))
        intro u hu
        rw [Finset.mem_singleton.mp hu]
        exact ⟨hEnd.1,hEnd.2.1⟩
      have hRaw' : ¬rawOfferWalkWithin (os h).toFinset
          (rawReplicaPriority (os h) x (fun _=>0)) k := by
        have hCl : rawReplicaPriority (os h) x (fun _=>0)=
          forwardNamedPrio (fun u : OfferType (os h)=>x (u,0)) := by
          funext T
          by_cases hT : T∈(os h).toFinset <;> simp [rawReplicaPriority,forwardNamedPrio,hT]
        rwa [hCl]
      have hTail : BannedPrivateUpper (host G h) (os h) k k D η 40 :=
        (hCal (host G h) seen hSeen (hEnd h hg)).2.2.2.1
      refine ⟨hg,?_,hRaw',hinit,E 0,E 1,E 2,hEnabled,?_,?_,
        (fun u hu=>(hEnd h hg).canonical u (List.mem_toFinset.mp hu)),
        (hEnd h hg).bounded,hExact,hTail,hExtra⟩
      · intro a b h
        have h₁ := hI (show x (a.1,0)=x (b.1,0) from by
          have ha : a.2=0 := Subsingleton.elim _ _
          have hb : b.2=0 := Subsingleton.elim _ _
          simpa only [ha,hb,Prod.eta] using (show x (a.1,a.2) = x (b.1,b.2) from h))
        exact Prod.ext h₁ (Subsingleton.elim _ _)
      · intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl|rfl|rfl <;> exact hRoot _
      · intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl|rfl|rfl <;> exact hCover _)
  exact hPrice.trans_eq (direct_dirty_series_cast n S.card q D η)

#print axioms eventually_native_direct_dirty_prefix
end
end JSP960.TrueFourCycle
