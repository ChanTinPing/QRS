module

public import CriticalQueryActualLateMaskRowJoin
public import CriticalQueryTrueCommonOracleStep
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem literal_physical_marks_stay_in_count_mask (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V) :
    actualLateMaskMarkSet G W r depth radius d h a z⊆lateOrdinalSurplusMask r depth radius (h.map Prod.fst) a := by
  cases a with
  | none => simp [actualLateMaskMarkSet]
  | some m =>
    let E := lateLocalRetainedMask r depth radius (h.map Prod.fst) m
    let code := lateLocalMaskCode m E
    let Y := fun y : Fin r=>(chronologicalOrderedBirths h).getD y.val d
    change physicalOrdinalSurplusReadout G Y m E code z⊆_
    rw [←late_local_mask_maps_to_ordinal_mask]
    intro a ha
    unfold physicalOrdinalSurplusReadout at ha
    split at ha <;> try simp at ha
    split at ha <;> try simp at ha
    obtain ⟨u,v,hE,_,rfl⟩:=ha
    exact mem_map.mpr ⟨(u,v),hE,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem map_law_const_dummy {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (P : FiniteLaw A) (b : B) : mapLaw P (fun _=>b)=dummy b := by
  classical
  apply eqLaw_of_mass
  funext z
  by_cases hb : b=z <;> simp [mapLaw,pushMass,dummy,hb,eq_comm,P.total]

omit [Fintype V] [DecidableEq V] in
theorem map_law_dummy_exact {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (a : A) (f : A→B) : mapLaw (dummy a) f=dummy (f a) := by
  classical
  apply finite_law_eq_of_path_means
  intro g
  rw [pathMean_mapLaw]
  unfold pathMean
  simp [dummy,ite_mul]

theorem literal_empty_mask_cost_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D β : ℝ) (hD : 0≤D) (hβ0 : 0≤β) (hβ : β≤1)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (P : FiniteLaw (OrderedArrival W V))
    (he : lateOrdinalSurplusMask r depth radius (h.map Prod.fst) a=∅) :
    let Q := mapLaw P (actualLateMaskMarkSet G W r depth radius d h a)
    let R := actualLateMaskRawLaw G W r depth radius d D β hD hβ h a
    halfMassL1 Q (mapLaw R singletonMark)=0 ∧ markMultiWeight Q=0 := by
  have hSets : actualLateMaskMarkSet G W r depth radius d h a=(fun _=>∅) := by
    funext z
    have h := literal_physical_marks_stay_in_count_mask G W r depth radius d h a z
    rw [he] at h
    exact subset_empty.mp h
  have hRates : actualLateMaskRates G W r depth radius d D h a=(fun _=>0) := by
    funext i
    unfold actualLateMaskRates
    rw [he]
    simp [maskedOrdinalRates]
  have hFit : (∑ i,actualLateMaskRates G W r depth radius d D h a i)≤β := by simp [hRates,hβ0]
  have hR : actualLateMaskRawLaw G W r depth radius d D β hD hβ h a=dummy none := by
    apply finite_option_law_eq_of_some
    intro i
    rw [actual_late_mask_raw_law_some G W r depth radius d D β hD hβ h a hFit,hRates]
    simp [dummy]
  have hConst : mapLaw P (actualLateMaskMarkSet G W r depth radius d h a)=dummy ∅ := by
    rw [hSets]
    exact map_law_const_dummy P ∅
  dsimp only
  rw [hConst,hR,map_law_dummy_exact]
  change halfMassL1 (dummy (∅ : Finset (Fin (W+3)×Fin r))) (dummy ∅)=0 ∧ markMultiWeight (dummy (∅ : Finset (Fin (W+3)×Fin r)))=0
  constructor
  · simp [halfMassL1]
  · classical
    unfold markMultiWeight
    apply sum_eq_zero
    intro H _
    by_cases hH : H=∅
    · simp [hH]
    · simp [dummy,hH,Ne.symm hH]

#print axioms literal_empty_mask_cost_zero
end
end JSP960.CriticalQuery.FixedSample

