module

public import CriticalQueryTrueResidualForestNativeCorePlantedCostAverage
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem TrueBFSRun.roots_eq_no_restart (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {ys : List (Observation V)}
    (hh : TrueBFSRun G S T ys F) (hn : ∀ x,.restart x∉ys) : F.roots=T.roots := by
  induction hh with
  | nil => rfl
  | cons T U F y w h H ih =>
    have hT := ih (fun x hx=>hn x (List.mem_cons_of_mem _ hx))
    cases h with
    | pop => exact hT
    | restart x h hx hd => exact False.elim (hn x (by simp))

omit [Fintype V] in
theorem TrueBFSRun.processed_card_le_initial_add_length (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {ys : List (Observation V)}
    (hh : TrueBFSRun G S T ys F) : F.processed.card≤T.processed.card+ys.length := by
  induction hh with
  | nil => simp
  | cons T U F y w h H ih =>
    cases h with
    | pop x old h born hn hb =>
      have hStep := card_insert_le x T.processed
      simp only [actualPop] at ih
      simp only [List.length_cons]
      omega
    | restart => simpa [actualRestart,Nat.add_assoc] using ih.trans (Nat.le_succ _)

theorem forest_planted_physical_row_depletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (K S : Finset V) {F : LiveState V} {ys : List (Observation V)}
    (hr : TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F)
    (hn : ∀ x,.restart x∉ys) (x : V) (hx : x∉F.processed)
    (D B : ℝ) (hD : ∀ y,degreeReal G y≤D) (hB : ∀ y,codegreeOff G y x≤B) :
    let U₀ := (univ : Finset V)\K
    let m := ((hostHits G x F.unseen).card:ℝ)
    F.unseen⊆U₀ ∧
      (U₀.card:ℝ)-(F.unseen.card:ℝ)≤(ys.length:ℝ)*D ∧
      0≤degreeReal G x-m ∧ degreeReal G x-m≤(K.card:ℝ)+(ys.length:ℝ)*B := by
  dsimp only
  let P := F.processed
  let J := neighborUnion G univ P
  let U₀ := (univ : Finset V)\K
  have hK : F.roots=K := by
    simpa [forestPlantedFIFOState] using hr.roots_eq_no_restart G S hn
  have hP : (P.card:ℝ)≤ys.length := by
    have h := hr.processed_card_le_initial_add_length G S
    simp only [forestPlantedFIFOState,card_empty,zero_add] at h
    exact_mod_cast h
  have hU := hr.actual_population G S univ (by simp [forestPlantedFIFOState,actualUnseen,neighborUnion])
  rw [hK] at hU
  have hCut : F.unseen=U₀\J := by
    rw [hU]
    ext v
    simp only [actualUnseen,U₀,J,P,mem_sdiff,mem_union]
    tauto
  have hUJ : F.unseen⊆U₀ := by rw [hCut]; exact sdiff_subset
  refine ⟨hUJ,?_,?_⟩
  · have hh : U₀.card≤F.unseen.card+J.card := by
      rw [hCut]
      have h := card_sdiff_add_card_inter U₀ J
      have h' : (U₀∩J).card≤J.card := card_le_card inter_subset_right
      omega
    have h' : (U₀.card:ℝ)-(F.unseen.card:ℝ)≤(J.card:ℝ) := by
      have h1 : (U₀.card:ℝ)≤(F.unseen.card:ℝ)+(J.card:ℝ) := by exact_mod_cast hh
      linarith only [h1]
    have hJ : (J.card:ℝ)≤∑ y∈P,degreeReal G y := by
      unfold J neighborUnion
      change _≤∑ y∈P,((hostHits G y univ).card:ℝ)
      have hNat : (P.biUnion fun y=>hostHits G y univ).card≤∑ y∈P,(hostHits G y univ).card :=
        card_biUnion_le
      exact_mod_cast hNat
    have hh0 : 0≤degreeReal G x := by unfold degreeReal; positivity
    have hD0 : 0≤D := hh0.trans (hD x)
    apply h'.trans (hJ.trans ?_)
    calc
      _ ≤ ∑ _y∈P,D := sum_le_sum (fun y _=>hD y)
      _ = (P.card:ℝ)*D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hD0
  · obtain ⟨h0,hL⟩ := forest_planted_fifo_actual_loss G S K.toList hr x hx
    rw [hK] at hL
    refine ⟨h0,hL.trans (add_le_add_right ?_ _)⟩
    have hB0 : 0≤B := by simpa [codegreeOff] using hB x
    calc
      _ ≤ ∑ _y∈P,B := sum_le_sum (fun y _=>hB y)
      _ = (P.card:ℝ)*B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hB0

#print axioms forest_planted_physical_row_depletion
end
end JSP960.CriticalQuery.FixedSample
