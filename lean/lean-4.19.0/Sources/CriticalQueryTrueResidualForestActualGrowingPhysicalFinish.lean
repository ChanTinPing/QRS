module

public import CriticalQueryTrueResidualForestActualWeightedUniformFinalBills
public import CriticalQueryTrueResidualForestActualGrowingStoppedCosts
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable FIFO Poissonization
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Whole weighted true forest debt vanishes once the actual frozen-fibre
comparison is fed by its pointwise physical sample transport. The only
input left on the forst cost is that per-stop transport (not a probability
or coupling assumption about the true deletion graph). -/
theorem native_stopped_forest_physical_finish_raw_roster (pow β C ε : ℝ)
    (hpow : 0<pow) (hβ : 0<β) (hC : 0≤C) (hε : 0<ε)
    (hβGate : ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ x, |degreeReal (terminalSampleHost n z) x-FixedRawHostWindow.mean (terminalSampleHost n z)|
        ≤(√(n:ℝ))^(1-β))
    (hWidth : ∀ᶠ n : ℕ in atTop,
      ((2*⌈(n:ℝ)^pow⌉₊+5:ℕ):ℝ)≤(√(n:ℝ))^(1/100:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
      let R := √(n:ℝ)
      let a := (159/200:ℝ)
      let G := terminalSampleHost n z
      let M := FixedRawHostWindow.mean G

      let T := nativeDensityTunedHorizon n a
      let J := nativeLateStart T
      let m := nativeLateForestComponentCap n
      let K := 3*m
      let U := (univ : Finset (Fin n))
      let d := ⌈(n:ℝ)^pow⌉₊
      let w := 2*d+5
      let eH := 40*(w:ℝ)^2*R^(-93/100:ℝ)
      let eC := C*R^(-17/20:ℝ)
      (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
      nativeRMSHostBad n 1 z=false →
      nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
      ∃ hr : r≤U.card, ∃ Δ B : ℕ, ∃ E : ℝ, (Δ:ℝ)≤2*R ∧ (B:ℝ)≤R^(1/200:ℝ) ∧
      (K:ℝ)≤R^(21/50:ℝ) ∧ (∀ x,(U.filter (G.Adj x)).card≤Δ) ∧
      (∀ x y,y≠x → (U.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B) ∧
      R/2≤M ∧ M≤3*R/4 ∧ 0≤E ∧
      let init := initCanonical U r hr
      let Q := fun S=>forestOriginalSliceDensityError G U S Δ K (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
      let badSource := fun S=>forestOriginalBadSource G U S R M E (R^(1-β)) K
      let phys (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        orderedForwardCursor G n j init w
      let P (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        retainedSliceLaw (phys j w).state.unseen (phys j w).quota (phys j w).valid
      let D (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        pathMean (P j w) (fun S=>R*(Q ((phys j w).state.processed∪S))^2)
      let A (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        pathMean (P j w) (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)
      let Bcost (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        pathMean (P j w) (fun S=>R*(if badSource ((phys j w).state.processed∪S) then 1 else 0))+
        pathMean (P j w) (fun S=>R*(if ∃ v∈S,d≤(hostHits G v S).card then 1 else 0))+
        pathMean (P j w) (fun S=>R*(if ∃ v∈S,m≤(rootedSampleComponent G S v).card then 1 else 0))
      ∀ forst : (j : ℕ)→Path (IntegerAction n×OrderedArrival n (Fin n)) j→ℝ,
      (∀ j≤T,∀ w,0<(orderedTrueTape G n j init).mass w →
        firstLateEmpty J j (mapPath Prod.fst j w)=some j →
        forst j w≤Real.sqrt (1296*D j w+72*(2*eH+4*eC)^2*A j w+36*Bcost j w)) →
      nativeStoppedWeightedCost G init n J T forst≤ε := by
  have hCost := native_stopped_forest_physical_costs_raw_roster pow β (ε^2/9000) hpow hβ (by positivity) hβGate
  have hFin := native_weighted_forest_uniform_cost_from_physical_bills.{0} C ε hC hε
  filter_upwards [hCost,hFin,hWidth,eventually_ge_atTop (1:ℕ)] with n hCost hFin hWidth hn
  intro z r
  dsimp only
  intro hRaw hz hU
  obtain ⟨hr,Δ,B,E,hΔ,hB,hK,hDeg,hCode,hML,hMU,hE,hD,hBS,hBW,hBC,hA⟩ := hCost z r hRaw hz hU
  refine ⟨hr,Δ,B,E,hΔ,hB,hK,hDeg,hCode,hML,hMU,hE,?_⟩
  dsimp only
  intro forst hforst
  let R := √(n:ℝ)
  let a := (159/200:ℝ)
  let G := terminalSampleHost n z
  let M := FixedRawHostWindow.mean G
  let T := nativeDensityTunedHorizon n a
  let J := nativeLateStart T
  let m := nativeLateForestComponentCap n
  let K := 3*m
  let U := (univ : Finset (Fin n))
  let d := ⌈(n:ℝ)^pow⌉₊
  let init := initCanonical U r hr
  let Q := fun S=>forestOriginalSliceDensityError G U S Δ K (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
  let badSource := fun S=>forestOriginalBadSource G U S R M E (R^(1-β)) K
  let phys (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    orderedForwardCursor G n j init w
  let P (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    retainedSliceLaw (phys j w).state.unseen (phys j w).quota (phys j w).valid
  let D (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    pathMean (P j w) (fun S=>R*(Q ((phys j w).state.processed∪S))^2)
  let A (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    pathMean (P j w) (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)
  let BS (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    pathMean (P j w) (fun S=>R*(if badSource ((phys j w).state.processed∪S) then 1 else 0))
  let BW (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    pathMean (P j w) (fun S=>R*(if ∃ v∈S,d≤(hostHits G v S).card then 1 else 0))
  let BC (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    pathMean (P j w) (fun S=>R*(if ∃ v∈S,m≤(rootedSampleComponent G S v).card then 1 else 0))
  let Bcost := fun j w=>BS j w+BW j w+BC j w
  have hD' : nativeStoppedWeightedCost G init n J T D≤ε^2/3000 :=
    hD.trans (by nlinarith only [sq_nonneg ε])
  have hA' : nativeStoppedWeightedCost G init n J T A≤70000000000*R^(323/200:ℝ) := hA
  have hBS' : nativeStoppedWeightedCost G init n J T BS≤ε^2/9000 := hBS
  have hBW' : nativeStoppedWeightedCost G init n J T BW≤ε^2/9000 := hBW
  have hBC' : nativeStoppedWeightedCost G init n J T BC≤ε^2/9000 := hBC
  have hB' : nativeStoppedWeightedCost G init n J T Bcost≤ε^2/3000 := by
    unfold Bcost
    rw [native_stopped_weighted_cost_add,native_stopped_weighted_cost_add]
    linarith only [hBS',hBW',hBC']
  have hPos {A : Type} [Fintype A] (P : FiniteLaw A) (f : A→ℝ) (hf : ∀ a,0≤f a) :
      0≤pathMean P f := sum_nonneg (fun a _=>mul_nonneg (P.nonneg a) (hf a))
  have hInd (a : Prop) [Decidable a] : 0≤R*(if a then 1 else 0) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    split <;> norm_num
  have hnz (j w) : 0≤D j w ∧ 0≤Bcost j w ∧ 0≤A j w := by
    refine ⟨?_,?_,?_⟩
    · exact hPos (P j w) _ (fun _=>mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    · exact add_nonneg (add_nonneg (hPos (P j w) _ (fun _=>hInd _)) (hPos (P j w) _ (fun _=>hInd _)))
        (hPos (P j w) _ (fun _=>hInd _))
    · exact hPos (P j w) _ (fun _=>sum_nonneg (fun _ _=>sq_nonneg _))
  exact hFin (Fin n) G init n J T ((2*d+5:ℕ):ℝ) (by positivity) hWidth D Bcost A
    forst hnz hD' hB' hA' hforst

#print axioms native_stopped_forest_physical_finish_raw_roster
end
end JSP960.CriticalQuery.FixedSample

