module

-- Uncompiled literal first-pair bin on the same accepted-prefix and full OFF rank.
public import TrueFourCycleHigherOffNativePaidBin
public import TrueFourCycleAdjacentOccupiedCellRate
public import TrueFourCycleAdjacentOccupiedCellCount
public import TrueFourCycleAdjacentActualRankCellPaid
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def adjacentOccupiedLiteralBinContribution (n : ℕ) (g : Graph)
    (cell : HigherOffTuple n→Finset (Fin 6)) (v : HigherOffTuple n) (bin : HigherOffBin) : ℝ :=
  if distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ bin.1=({0,1}:Finset (Fin 4)) ∧
      adjacentOccupiedInCell v (bin.2.image (higherOffSixEdges v)) ∧ bin.2=cell v then
    suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
      (nativeRimOffReadout (physicalCompleteOffers n) g v.1 v.2.1 v.2.2.1 v.2.2.2)
      (nativePrefixMeanDensity n g) bin.1
  else 0

/-- Fixed-column specialization. Both charges are literal native clock
events on the same fixed seeded fibre, with the original accepted law. -/
theorem adjacent_occupied_native_one_paid_bin
    (n : ℕ) (hn : 1≤n) (p : ℝ) (hp : 0≤p ∧ p≤(n:ℝ)^(-49/100:ℝ))
    (v : HigherOffTuple n) (bin : HigherOffBin)
    (hDist : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (hActive : bin.1=({0,1}:Finset (Fin 4)))
    (corner : Fin 4↪ℕ) (hSeen : Finset.univ.map corner=higherOffSeen v)
    (hRim : ∀ i,higherOffPhysicalRim corner i=nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i)
    (seed : Finset Edge) (hSeedCode : seed=bin.2.image (higherOffSixEdges v))
    (hOcc : adjacentOccupiedInCell v seed)
    (hLive : bin.1⊆higherOffCellLive v seed)
    (label : Fin bin.1.card ≃ bin.1) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let k := nativeTerminalDepth n
    let D := prefixLaw T H g
    let S := bin.1
    let r := seed.card
    let _ell := (Sᶜ\higherOffCellLive v seed).card
    let rim (i : Fin S.card) := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 (label i).val
    let os (h : PrefixTrace H) := higherOffNativeRoster T (host g h) (higherOffSeen v)
    let init (h : PrefixTrace H) := higher_off_native_roster_eligible T (host g h) (higherOffSeen v)
    let roots (h : PrefixTrace H) (i : Fin S.card) : Call Unit (host g h) (os h) k :=
      higherOffNativeSingleton k (rim i)
    let X (h : PrefixTrace H) := OfferType (os h)×Fin (S.card+1)→ℝ
    let μ (h : PrefixTrace H) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let Q (h : PrefixTrace H) := nativePrefixMeanDensity n (host g h)
    let cellKeep (h : PrefixTrace H) := higherOffNativeKeep n h=true ∧ seed=within (higherOffSeen v) (host g h).toFinset
    let E (h : PrefixTrace H) : Set (X h) := {x | cellKeep h ∧ higherOffTerminalClockGate k x ∧
      1≤(extraSnapshot (actualPresentation Unit (host g h) (os h) k (init h)) seed (higherOffSeen v)
        (mixedTrace (actualPresentation Unit (host g h) (os h) k (init h)) k
          (higherOffPhysicalJobs (roots h) x))).card}
    let _R (h : PrefixTrace H) : Set (X h) := {x | cellKeep h ∧ ¬higherOffTerminalClockGate k x}
    (∀ h, higherOffNativeKeep n h=true → Canonical (host g h) ∧ (host g h).Nodup ∧
      0≤Q h ∧ Q h≤(n:ℝ)^(-49/100:ℝ)) →
    (∀ h,cellKeep h →
      (∀ i,coversFocus (higherOffSeen v) (physicalCall (roots h i)).focus) ∧
      (os h).Nodup) →
    mixedClockMass D μ E≤(n:ℝ)^(113/100:ℝ)*p^(r+3) →
    (∀ h,cellKeep h → ((μ h) {x | ¬higherOffTerminalClockGate k x}).toReal≤(n:ℝ)^(-10:ℝ)) →
    mean D (fun h=>if higherOffNativeKeep n h then
      |adjacentOccupiedLiteralBinContribution n (host g h) (higherOffNativeCell (host g h)) v bin| else 0)
      ≤ 2*(n:ℝ)^(-279/100:ℝ) := by
  intro T g H k D S r ell rim os init roots X μ Q cellKeep E R hG hRoot hEx hRaw
  have hRaw' : mixedClockMass D μ R≤(n:ℝ)^(-10:ℝ) :=
    higher_off_restricted_raw_fee D μ cellKeep _ _ (by positivity) (fun w _ hw=>hRaw w hw)
  apply adjacent_occupied_paid_one_cell_rate D μ E R (higherOffNativeKeep n) Q _ n p r ell
    (by exact_mod_cast hn) hp (adjacent_occupied_five_power_count v hDist seed hOcc S hLive)
    (fun w _ hw=>(hG w hw).2.2) _ hEx hRaw'
  intro w _ hw
  have hCanon := (hG w hw).1
  by_cases hb : bin.2=higherOffNativeCell (host g w) v
  · have hSeed : seed=within (higherOffSeen v) (host g w).toFinset := by
      rw [hSeedCode,hb,higher_off_induced_cell_exact _ _ hCanon]
    have hh : cellKeep w := ⟨hw,hSeed⟩
    have hMem (i : Fin S.card) : rim i∈seed :=
      (Finset.mem_filter.mp (hLive (label i).property)).2
    have hGraph (i : Fin S.card) : rim i∈(host g w).toFinset := by
      have h := hMem i
      rw [hSeed] at h
      exact (Finset.mem_filter.mp h).1
    have hPar (i : Fin S.card) :=
      higher_off_native_singleton_parent (G:=host g w) (os:=os w) k (rim i)
    have hFocus (i : Fin S.card) :=
      higher_off_native_singleton_focus (G:=host g w) (os:=os w) k (rim i) (hGraph i)
    have hHosts (U : Offer) (hU : U∈os w) : faceEdges U⊆(host g w).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr ((eligible_iff_edges.mp (init w U hU)) e (mem_faceEdges.mp he))
    have hCan (e) (he : e∈(host g w).toFinset) := hCanon e (List.mem_toFinset.mp he)
    have hAct : S.Nonempty := by
      change bin.1.Nonempty
      rw [hActive]
      exact ⟨0,by simp⟩
    have hClock := adjacent_actual_rank_cell_paid (B:=k) T (host g w)
      v.1 v.2.1 v.2.2.1 v.2.2.2 S label hAct k corner hRim (hG w hw).2.1
    have hEq := higher_off_same_native_bin_roster T (host g w) v
    -- Eliminate the literal list equality once, before creating the dependent calls.
    rw [←hEq] at hClock
    have hDebt := hClock (init w) (roots w) (rootCall () ∅) (hRoot w hh).2
      (fun U hU=>by rw [hSeen]; exact higher_off_native_roster_enabled T (host g w) _ U hU)
      hPar hFocus (fun i=>by rw [hSeen,←hSeed]; exact hMem i)
      (fun i=>by rw [hSeen]; exact (hRoot w hh).1 i) hHosts hCan
    have hQ := (hG w hw).2.2
    have hQ1 : Q w≤1 := hQ.2.trans (by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
    have hFinal := higher_off_native_bin_passive T (host g w) v seed hSeed S (Q w) _
      ⟨hQ.1,hQ1⟩ (show _≤(μ w (R w)).toReal+(μ w (E w)).toReal from by
        simpa [μ,R,E,cellKeep,hh,hSeen,hSeed] using! hDebt)
    have hOcc' := hOcc
    rw [hSeedCode] at hOcc'
    have hBin : adjacentOccupiedLiteralBinContribution n (host g w)
        (higherOffNativeCell (host g w)) v bin =
        suffixPartitionContribution (suffixLaw T (host g w))
          (nativeRimOffReadout T (host g w) v.1 v.2.1 v.2.2.1 v.2.2.2) (Q w) S := by
      unfold adjacentOccupiedLiteralBinContribution
      rw [ite_eq_left ⟨hDist,hActive,hOcc',hb⟩]
    rw [hBin]
    refine hFinal.trans_eq ?_
    change ((μ w (R w)).toReal+(μ w (E w)).toReal)*Q w^ell = _
    rw [mul_comm _ (Q w^ell),add_comm (μ w (R w)).toReal (μ w (E w)).toReal]
  · have h0 : 0≤Q w := (hG w hw).2.2.1
    have hZero : adjacentOccupiedLiteralBinContribution n (host g w)
        (higherOffNativeCell (host g w)) v bin=0 := by
      unfold adjacentOccupiedLiteralBinContribution
      rw [ite_eq_right (fun h=>hb h.2.2.2)]
    rw [hZero,abs_zero]
    exact mul_nonneg (pow_nonneg h0 _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

#print axioms adjacent_occupied_native_one_paid_bin
end
end JSP960.TrueFourCycle
