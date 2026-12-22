module

public import CriticalQuerySeededReferenceCanvasKernel
public import CriticalQuerySeededReferenceConditionalLaw
public import CriticalQueryTrueResidualForestNativeCorePlantedCanvasCompare
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 2500000 in
private theorem seeded_reference_fin_count_law {r : ℕ} (roots : List (Fin r)) (hND : roots.Nodup)
    (T W H : ℕ) (hr : 0<r) (hT : 2*T≤r) (hW : r≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (r:ℝ)*q<1)
    (Z : Finset (Finset (Fin r))) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A) :
    let μ := (r:ℝ)*q
    let P := bitField (E:=Finset (Fin r)) q hq.le hq1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    let out := referenceGraphReportPath
      (seededReferenceCountStep (univ : Finset (Fin r)) roots (seededReferenceCapGate T) W) H 0
    EventTVBound (mapLaw Q out).mass
      (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H).mass
      (seededReferenceProductionDebt r roots.length T W H q μ) := by
  exact seeded_reference_conditioned_path_law_to_plain_card (univ : Finset (Fin r)) r (by simp)
    roots (subset_univ _) hND T W H hr hT hW hH hHT q hq hq1 hSub Z hZ A hA

set_option maxHeartbeats 4000000 in
theorem seeded_reference_conditioned_labelled_canvas_tv {r : ℕ} (roots : List (Fin r)) (hND : roots.Nodup)
    (T W H : ℕ) (hr : 0<r) (hT : 2*T≤r) (hW : r≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (r:ℝ)*q<1)
    (d : Fin r) (Z : Finset (Finset (Fin r))) (seed : Finset (ℕ×ℕ))
    (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (hSeedIdx : ∀ e∈seed,e.1<roots.length∧e.2<roots.length)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A)
    (hSeed : ∀ x,seededPinClause A x →
      forestPlantedMapPairs roots d seed=seededOrderedOf (Z.filter (fun e=>x e=true))) :
    let μ := (r:ℝ)*q
    let P := bitField (E:=Finset (Fin r)) q hq.le hq1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    EventTVBound (applyFiniteRandomKernel Q (seededReferencePhysicalCanvas roots T W H)).mass
      (applyFiniteRandomKernel (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H)
        (seededReferenceCanonicalCanvas r W H seed roots.length)).mass
      (seededReferenceProductionDebt r roots.length T W H q μ+(T:ℝ)^2*q) := by
  intro μ P Q
  let L := pathLaw (forestPlantedVisibleKernel roots.length W μ (by dsimp [μ]; positivity)) [] H
  let K := seededReferenceCanonicalCanvas r W H seed roots.length
  let J := seededReferencePhysicalCanvas roots T W H
  let g := seededReferenceCapGate (V:=Fin r) T
  let out := referenceGraphReportPath (seededReferenceCountStep univ roots g W) H 0
  let bad (x : Finset (Fin r)→Bool) := (seededReferenceState univ roots g x H).found.card≤T ∧
    ∃ e∈seededReferenceUnreadEdges univ roots g H x Z,x e=true
  have hb : probability Q bad≤(T:ℝ)^2*q := by
    change eventProb Q bad≤_
    exact seeded_reference_unread_extra_given_pins univ roots g H T Z A q hq.le hq1.le hA
  have hAgree (x : Finset (Fin r)→Bool) (hx : 0<Q.mass x) (hb : ¬bad x) : J x=(K∘out) x := by
    let s := seededReferenceState univ roots g x H
    have hPin : seededPinClause A x := by
      by_contra hn
      have hZero : Q.mass x=0 := by
        unfold Q nativeConditionalFiniteLaw tiltedMass vetoWeight
        simp [hn]
      rw [hZero] at hx
      exact (lt_irrefl _) hx
    unfold J K seededReferencePhysicalCanvas seededReferenceCanonicalCanvas
    change (if nativeCyclicCanonicalForestLegal r W H roots.length (out x) then _ else _) =
      (if nativeCyclicCanonicalForestLegal r W H roots.length (out x) then _ else _)
    by_cases hh : nativeCyclicCanonicalForestLegal r W H roots.length (out x)
    · rw [ite_eq_left hh,ite_eq_left hh]
      have hSize := (seeded_reference_legal_is_closed roots hND T W H hW x d hh).2.trans hHT
      have hNo (e : Finset (Fin r)) (he : e∈seededReferenceUnreadEdges univ roots g H x Z) : x e=false := by
        cases heq : x e
        · rfl
        · exact (hb ⟨hSize,e,he,heq⟩).elim
      obtain ⟨hhR,hExact⟩ := seeded_reference_closed_labelled_canvas roots hND T W H hW x d Z seed
        hZ hSeedIdx (hSeed x hPin) hNo
      exact hExact.symm
    · rw [ite_eq_right hh,ite_eq_right hh]
  have hThin := (forest_same_source_random_kernel_agree_except Q J (K∘out) bad hAgree).trans hb
  have hCount : EventTVBound (mapLaw Q out).mass L.mass
      (seededReferenceProductionDebt r roots.length T W H q μ) :=
    seeded_reference_fin_count_law roots hND T W H hr hT hW hH hHT q hq hq1 hSub Z
      (fun e he=>(hZ e he).2) A hA
  have hPgw := (mass_l1_common_random_kernel_contracts (mapLaw Q out) L K).trans
    (halfMassL1_le_of_EventTV (mapLaw Q out) L _ hCount)
  rw [forest_apply_kernel_map_input] at hPgw
  change EventTVBound (applyFiniteRandomKernel Q J).mass (applyFiniteRandomKernel L K).mass _
  have hComb : halfMassL1 (applyFiniteRandomKernel Q J) (applyFiniteRandomKernel L K)≤
      seededReferenceProductionDebt r roots.length T W H q μ+(T:ℝ)^2*q := by
    calc
      _ ≤ halfMassL1 (applyFiniteRandomKernel Q J) (applyFiniteRandomKernel Q (K∘out))+
          halfMassL1 (applyFiniteRandomKernel Q (K∘out)) (applyFiniteRandomKernel L K) :=
        halfMassL1_triangle _ _ _
      _ ≤ (T:ℝ)^2*q+seededReferenceProductionDebt r roots.length T W H q μ := add_le_add hThin hPgw
      _ = _ := add_comm _ _
  exact fun U=>(eventTV_of_halfMassL1 _ _ U).trans hComb

#print axioms seeded_reference_conditioned_labelled_canvas_tv
end
end JSP960.CriticalQuery.FixedSample
