module

public import CriticalQueryActualLateVisibleMask
public import CriticalQueryActualLateSurplusOrdinalReadout
public import CriticalQueryActualLateMaskedHazard
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def lateLocalPositionEmbedding {W r : ℕ} (m : Fin (W+3)) :
    (Fin m.val×Fin r)↪(Fin (W+3)×Fin r) :=
  (Fin.castLEEmb m.isLt.le).prodMap (Function.Embedding.refl _)

def lateLocalRetainedMask {W : ℕ} (r depth radius : ℕ) (h : List (IntegerAction W))
    (m : Fin (W+3)) : Finset (Fin m.val×Fin r) :=
  if depth≤(layerOrdinalFromCounts h).queue.generation then
    (univ : Finset (Fin m.val)).product (lateOrdinalOldSlots r radius h)
  else ∅

theorem late_local_mask_maps_to_ordinal_mask {W : ℕ} (r depth radius : ℕ)
    (h : List (IntegerAction W)) (m : Fin (W+3)) :
    (lateLocalRetainedMask r depth radius h m).map (lateLocalPositionEmbedding m)=
      lateOrdinalSurplusMask r depth radius h (some m) := by
  by_cases hg : depth≤(layerOrdinalFromCounts h).queue.generation
  · simp only [lateLocalRetainedMask,lateOrdinalSurplusMask,if_pos hg]
    ext e
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩:=mem_map.mp he
      exact mem_product.mpr ⟨mem_Iio.mpr j.1.isLt,(mem_product.mp hj).2⟩
    · intro he
      obtain ⟨he1,he2⟩:=mem_product.mp he
      have hlt : e.1<m := mem_Iio.mp he1
      let b : Fin m.val := ⟨e.1.val,hlt⟩
      exact mem_map.mpr ⟨(b,e.2),mem_product.mpr ⟨mem_univ _,he2⟩,Prod.ext (Fin.ext rfl) rfl⟩
  · simp [lateLocalRetainedMask,lateOrdinalSurplusMask,hg]

def lateLocalMaskCode {W r : ℕ} (m : Fin (W+3)) (S : Finset (Fin m.val×Fin r)) :
    ↥S↪(Fin (W+3)×Fin r) :=
  (Function.Embedding.subtype (fun z=>z∈S)).trans (lateLocalPositionEmbedding m)

omit [Fintype V] [DecidableEq V] in
def actualLateMaskMarkSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (z : OrderedArrival W V) : Finset (Fin (W+3)×Fin r) :=
  match a with
  | none => ∅
  | some m =>
    let S := lateLocalRetainedMask r depth radius (h.map Prod.fst) m
    physicalOrdinalSurplusReadout G (fun i : Fin r=>(chronologicalOrderedBirths h).getD i.val d)
      m S (lateLocalMaskCode m S) z

def actualLateMaskRates (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D : ℝ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) :
    (Fin (W+3)×Fin r)→ℝ :=
  let old := h.map Prod.fst
  let labels := chronologicalOrderedBirths h
  let x := labels.getD (ordinalPopCount old) d
  maskedOrdinalRates (lateOrdinalSurplusMask r depth radius old a)
    (fun i=>codegreeOff G x (labels.getD i.val.2.val d)/D)

theorem actual_late_mask_rates_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D : ℝ) (hD : 0≤D)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (i : Fin (W+3)×Fin r) :
    0≤actualLateMaskRates G W r depth radius d D h a i := by
  unfold actualLateMaskRates
  apply masked_ordinal_rate_nonneg
  intro j
  apply div_nonneg _ hD
  unfold codegreeOff
  split <;> positivity

def actualLateMaskRawLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D β : ℝ) (hD : 0≤D) (hβ : β≤1)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) :
    FiniteLaw (Option (Fin (W+3)×Fin r)) :=
  if hfit : (∑ i,actualLateMaskRates G W r depth radius d D h a i)≤β then
    categoricalHazard _ (actual_late_mask_rates_nonneg G W r depth radius d D hD h a) (hfit.trans hβ)
  else dummy none

theorem actual_late_mask_raw_law_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D β : ℝ) (hD : 0≤D) (hβ : β≤1) (hβ0 : 0≤β)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) :
    probability (actualLateMaskRawLaw G W r depth radius d D β hD hβ h a) (fun z=>z≠none)≤β := by
  rw [←raw_some_sum_eq]
  unfold actualLateMaskRawLaw
  split
  · rename_i hfit
    exact hfit
  · apply le_trans _ hβ0
    simp [dummy]

theorem actual_late_mask_raw_law_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (D β : ℝ) (hD : 0≤D) (hβ : β≤1)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (hf : (∑ j,actualLateMaskRates G W r depth radius d D h a j)≤β)
    (i : Fin (W+3)×Fin r) :
    (actualLateMaskRawLaw G W r depth radius d D β hD hβ h a).mass (some i)=
      actualLateMaskRates G W r depth radius d D h a i := by
  unfold actualLateMaskRawLaw
  rw [dif_pos hf]
  rfl

theorem actual_late_mask_rates_sum_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (W r depth radius : ℕ) (d : V) (D : ℝ) (hD : 0<D)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) :
    (∑ i,actualLateMaskRates G W r depth radius d D h a i)≤
    ((lateOrdinalSurplusMask r depth radius (h.map Prod.fst) a).card:ℝ)*Wh.B/D := by
  unfold actualLateMaskRates
  rw [sum_masked_ordinal_rates]
  let S := lateOrdinalSurplusMask r depth radius (h.map Prod.fst) a
  calc
    _≤∑ _i : ↥S,(Wh.B:ℝ)/D := by
      apply sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ hD.le
      by_cases he : (chronologicalOrderedBirths h).getD (ordinalPopCount (h.map Prod.fst)) d=
          (chronologicalOrderedBirths h).getD i.val.2.val d
      · simp only [codegreeOff,he,if_pos rfl]
        positivity
      · exact Wh.codegrees _ _ he
    _=_ := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,S]; ring

#print axioms actual_late_mask_rates_sum_bound
end
end JSP960.CriticalQuery.FixedSample

