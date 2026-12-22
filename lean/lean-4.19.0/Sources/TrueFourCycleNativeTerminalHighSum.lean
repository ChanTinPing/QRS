module

public import TrueFourCycleNativeTerminalEndpoint
public import TrueFourCycleNativeTerminalHighFixed
public import TrueFourCycleNativeTerminalPhysicalIndex
@[expose] public section

/-! Pay every true high pair by a fixed label in the original
complete roster. The injection changes with the prefix only before
the nonnegative sums are exchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem prefix_host_is_subgraph {steps : ℕ} (g : Graph) (h : PrefixTrace steps) :
    (host g h).toFinset⊆g.toFinset := by
  induction steps generalizing g with
  | zero => exact Finset.Subset.rfl
  | succ z ih =>
    obtain ⟨a,hs⟩ := h
    change (host (JSP960.BookSingleSurvival.PrefixMixture.advance g a) hs).toFinset⊆g.toFinset
    apply (ih _ hs).trans
    cases a with
    | none => exact Finset.Subset.rfl
    | some t =>
      intro e he
      exact List.mem_toFinset.mpr (mem_of_mem_remove (List.mem_toFinset.mp he))

def terminalSeenEdges (e f : Edge) : Finset ℕ := {e.1,e.2,f.1,f.2}

theorem terminal_seen_edges_card (e f : Edge) : (terminalSeenEdges e f).card≤4 := by
  unfold terminalSeenEdges
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three _)

theorem physical_triple_sum_nineteen {A B : Type*} [Fintype A] [Fintype B]
    {n : ℕ} (hn : 0<n) (hA : Fintype.card A≤n^3) (hB : Fintype.card B≤n^2)
    (f : A×(B×B)→ℝ) (h : ∀ z,f z≤(n:ℝ)^(-19:ℝ)) :
    (∑ z,f z)≤(n:ℝ)^(-12:ℝ) := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hAR : (Fintype.card A:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hA
  have hBR : (Fintype.card B:ℝ)≤(n:ℝ)^2 := by exact_mod_cast hB
  have hPow := pow_le_pow_left₀ (Nat.cast_nonneg _) hBR 2
  calc
    _ ≤ ∑ _ : A×(B×B),(n:ℝ)^(-19:ℝ) := Finset.sum_le_sum (fun z _ => h z)
    _ = (Fintype.card A:ℝ)*(Fintype.card B:ℝ)^2*(n:ℝ)^(-19:ℝ) := by
      simp only [Finset.sum_const,_root_.nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,pow_two]
    _ ≤ (n:ℝ)^3*((n:ℝ)^2)^2*(n:ℝ)^(-19:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hAR hPow (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [←pow_mul,←pow_add,←Real.rpow_natCast,←Real.rpow_add hN]
      congr 1
      norm_num

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem eventually_native_terminal_high_sum {u a : ℝ} (hu : 0<u) (ha : 0<a) (haThin : a≤2*sharedCutEta)
    (δ : ℕ→ℝ) (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop),
      let H := lowerCommonSteps n
      let Q := prefixLaw T H g
      ∀ (keep : PrefixTrace H→Prop)
        (_hKeep : ∀ h,keep h → traceGood good 0 g h ∧ NativeTerminalEndpoint n a T (host g h))
        (_hTrack : InducedSpreadTracker T good (nativeTerminalWidth n) H n (lowerCommonM₀ n)
          (δ n) (lowerCommonEll n))
        (_hCanon : Canonical g)
        (_hOfferBound : T.card≤n^3) (_hEdgeBound : g.toFinset.card≤n^2),
      (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalHighSum n T (host g h) else 0))≤
        (n:ℝ)^(-12:ℝ) := by
  filter_upwards [eventually_native_terminal_high_fixed_physical δ hu ha hδ,
    eventually_native_terminal_banned_private ha haThin (2+2*(19*40)),
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hFixed hBanned hN hn
  intro T g good H Q keep hKeep hTrack hCanon hOfferBounds hEdgeBounds
  classical
  let k := nativeTerminalDepth n
  let eta := 3*(n:ℝ)^(-a/4)
  let D := lowerCommonD n
  let os (h : PrefixTrace H) := suffixCatalog T (host g h)
  let d (h : PrefixTrace H) := Fintype.card (OfferType (os h))
  let lab (h : PrefixTrace H) : Fin (d h) ≃ OfferType (os h) := c4SuffixLabel T (host g h)
  let E := HostEdge g
  let I := (↑T)×(E×E)
  let J (h : PrefixTrace H) := Fin (d h)×(HostEdge (host g h)×HostEdge (host g h))
  let ν (h : PrefixTrace H) : Measure (OfferType (os h)×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  have hOS (h : PrefixTrace H) : (os h).toFinset⊆T := by
    simp [os,suffixCatalog,liveProposals,Finset.filter_subset]
  let key (h : PrefixTrace H) : J h ↪ I :=
    ⟨fun j => (⟨(lab h j.1).val,hOS h (lab h j.1).property⟩,
      ⟨j.2.1.val,prefix_host_is_subgraph g h j.2.1.property⟩,
      ⟨j.2.2.val,prefix_host_is_subgraph g h j.2.2.property⟩),fun j l he =>
      Prod.ext ((lab h).injective (Subtype.ext (congrArg (fun i : I => i.1.val) he)))
        (Prod.ext (Subtype.ext (congrArg (fun i : I => i.2.1.val) he))
          (Subtype.ext (congrArg (fun i : I => i.2.2.val) he)))⟩
  obtain ⟨_,_,_,_,_,hk,_,_,_,_⟩ := hN
  have hEqD : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    unfold D lowerCommonD actualCodegreeTarget wheelCutDensity wheelCutMass
    rfl
  have localCal (h : PrefixTrace H) (hG : NativeTerminalEndpoint n a T (host g h)) :
      BannedPrivateUpper (host g h) (os h) k k D eta (2+2*(19*40)) := by
    have hLive (e : Edge) (he : e∈(host g h).toFinset) :
        |((edgeHitChoices (os h).toFinset e).card:ℝ)-
          wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n)|≤
            (n:ℝ)^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
      rw [←hEqD,show (os h).toFinset=liveProposals T (host g h) from by simp [os,suffixCatalog]]
      exact hG.live e he
    have hCal := hBanned (host g h) (os h) k k (c4_suffix_catalog_eligible T (host g h))
      hG.full_pool (fun e he => hG.canonical e (List.mem_toFinset.mp he)) hG.bounded
        hLive hG.wheels (by rw [←hEqD]; exact hk) le_rfl
    rw [←hEqD] at hCal
    exact hCal
  let legal (j : I) (h : PrefixTrace H) :=
    keep h ∧ j.1.val∈(os h).toFinset ∧
    j.2.1.val∈(host g h).toFinset ∧ j.2.2.val∈(host g h).toFinset ∧
    j.2.2.val∉forwardBadPartner (os h).toFinset j.2.1.val
  let conf (j : I) (h : PrefixTrace H) (hl : legal j h) :
      ActualFourOverflowHost Unit (host g h) (os h) k k n j.2.1.val j.2.2.val
        (terminalSeenEdges j.2.1.val j.2.2.val) D eta :=
    let e : HostEdge (host g h) := ⟨j.2.1.val,hl.2.2.1⟩
    let f : HostEdge (host g h) := ⟨j.2.2.val,hl.2.2.2.1⟩
    let i := (lab h).symm ⟨j.1.val,hl.2.1⟩
    let hG := (hKeep h hl.1).2
    nativeActualFourOverflowHost (c4_suffix_catalog_eligible T (host g h)) (lab h) i e f hl.2.2.2.2
      (fun e he => hG.canonical e (List.mem_toFinset.mp he)) hG.bounded le_rfl (localCal h hG)
  let cfg (j : I) (h : PrefixTrace H) :=
    if hl : legal j h then some (conf j h hl) else none
  let A (h : PrefixTrace H) (j : J h) : Set (OfferType (os h)×Bool→ℝ) :=
    if keep h then nativeTerminalHighPairEvent (c4_suffix_catalog_eligible T (host g h)) (lab h) j.1 k k 38 j.2
    else ∅
  let C (j : I) (h : PrefixTrace H) : Set (OfferType (os h)×Bool→ℝ) :=
    {x | traceGood good 0 g h ∧ ∃ S,cfg j h=some S ∧ actualFourOverflow S (nativeFin2Tape x)}
  have hCover (h : PrefixTrace H) (_hh : h∈Q.outcomes) (j : J h) : A h j⊆C (key h j) h := by
    intro x hx
    by_cases hK : keep h
    · have hx' : x∈nativeTerminalHighPairEvent (c4_suffix_catalog_eligible T (host g h))
          (lab h) j.1 k k 38 j.2 := by simpa only [A,ite_eq_left hK] using hx
      have hl : legal (key h j) h :=
        ⟨hK,(lab h j.1).property,j.2.1.property,j.2.2.property,hx'.2.1⟩
      refine ⟨(hKeep h hK).1,conf (key h j) h hl,?_,?_⟩
      · exact dite_eq_left hl
      · let m := nativeActualFourOverflowHost (c4_suffix_catalog_eligible T (host g h)) (lab h)
          ((lab h).symm ((lab h) j.1)) j.2.1 j.2.2 hx'.2.1
          (fun e he => (hKeep h hK).2.canonical e (List.mem_toFinset.mp he))
          (hKeep h hK).2.bounded le_rfl (localCal h (hKeep h hK).2)
        change actualFourOverflow m (nativeFin2Tape x)
        dsimp only [m]
        rw [Equiv.symm_apply_apply]
        exact native_terminal_high_pair_maps_to_overflow (c4_suffix_catalog_eligible T (host g h))
          (lab h) j.1 j.2.1 j.2.2 hx'.2.1
          (fun e he => (hKeep h hK).2.canonical e (List.mem_toFinset.mp he))
          (hKeep h hK).2.bounded le_rfl (localCal h (hKeep h hK).2) hx'
    · simp [A,hK] at hx
  have hEach (j : I) : mixedClockMass Q ν (C j)≤(n:ℝ)^(-19:ℝ) := by
    by_cases hne : j.2.1.val≠j.2.2.val
    · exact hFixed T g good j.2.1.val j.2.2.val hne _ (terminal_seen_edges_card _ _)
        hTrack (fun e he => hCanon e (List.mem_toFinset.mp he)) os (cfg j) (C j) (fun _ _ hx => hx)
    · have hEmpty (h : PrefixTrace H) : ¬legal j h := by
        intro h
        exact h.2.2.2.2 ((forwardBadPartner_mem _ _ _).mpr (Or.inl (not_ne_iff.mp hne).symm))
      have hZ (h : PrefixTrace H) : C j h=∅ := by
        have hNone : cfg j h=none := dite_eq_right (hEmpty h)
        ext x
        change (traceGood good 0 g h ∧ ∃ S,cfg j h=some S ∧ actualFourOverflow S (nativeFin2Tape x)) ↔
          x∈(∅ : Set (OfferType (os h)×Bool→ℝ))
        rw [hNone]
        simp
      simp only [mixedClockMass,hZ,measure_empty,ENNReal.toReal_zero,mul_zero,Finset.sum_const_zero]
      positivity
  have hSum := mixed_clock_physical_index_sum Q ν
    (fun h => by unfold ν PriorityClockLaw.clockMeasure; infer_instance) key A C hCover
  have hA (h : PrefixTrace H) :
      (∑ j : J h,(ν h (A h j)).toReal) =
        if keep h then nativeTerminalHighSum n T (host g h) else 0 := by
    by_cases hK : keep h
    · simp only [hK,ite_true,A]
      exact Fintype.sum_prod_type _
    · simp [hK,A]
  have hCombine : (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalHighSum n T (host g h) else 0)) =
      ∑ h∈Q.outcomes,Q.weight h*(∑ j : J h,(ν h (A h j)).toReal) :=
    Finset.sum_congr rfl (fun h _ => congrArg (fun x : ℝ => Q.weight h*x) (hA h).symm)
  have hCardA : Fintype.card (↑T)≤n^3 := by rwa [Fintype.card_coe]
  have hCardB : Fintype.card E≤n^2 := by
    change Fintype.card (↑g.toFinset)≤n^2
    rwa [Fintype.card_coe]
  exact hCombine.le.trans (hSum.trans (physical_triple_sum_nineteen (show 0<n by omega) hCardA hCardB
    (fun j => mixedClockMass Q ν (C j)) hEach))

end
end JSP960.TrueFourCycle

