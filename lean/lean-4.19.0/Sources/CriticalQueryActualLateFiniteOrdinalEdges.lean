module

public import CriticalQueryActualLateTrueSampleSupport
public import CriticalQueryActualLateReferenceStopGeometry
public import CriticalQueryActualLateGraphRelabel
public import Mathlib.Data.List.NodupEquivFin
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def finiteOrdinalPairs (k : ℕ) (U : Finset (ℕ×ℕ)) : Finset (Fin k×Fin k) :=
  univ.filter (fun e=>(e.1.val,e.2.val)∈U)

theorem finite_ordinal_pairs_exact_image {V : Type*} [DecidableEq V]
    (k : ℕ) (U : Finset (ℕ×ℕ)) (f : ℕ→V)
    (hb : ∀ e∈U,e.1<k ∧ e.2<k) :
    (finiteOrdinalPairs k U).image (Prod.map (fun i : Fin k=>f i.val) (fun i : Fin k=>f i.val))=
      U.image (Prod.map f f) := by
  ext ab
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩:=mem_image.mp ha
    exact mem_image.mpr ⟨(e.1.val,e.2.val),(mem_filter.mp he).2,rfl⟩
  · intro ha
    obtain ⟨e,he,rfl⟩:=mem_image.mp ha
    obtain ⟨h1,h2⟩:=hb e he
    exact mem_image.mpr ⟨(⟨e.1,h1⟩,⟨e.2,h2⟩),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem getD_fin_of_nodup_injective (L : List V) (d : V) (hL : L.Nodup) :
    Function.Injective (fun i : Fin L.length=>L.getD i.val d) := by
  intro i j h
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt,
    Option.getD_some] at h
  exact hL.get_inj_iff.mp h

theorem read_enumeration_exact_pullback {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (E : Finset (I×I)) (f : I→V) (hf : Function.Injective f) :
    readEnumerationPairs f (E.image (Prod.map f f))=E := by
  ext z
  constructor
  · intro he
    obtain ⟨a,ha,hh⟩:=mem_image.mp (mem_filter.mp he).2
    have hEq : a=z := Prod.ext (hf (congrArg Prod.fst hh)) (hf (congrArg Prod.snd hh))
    exact hEq ▸ ha
  · intro he
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨z,he,rfl⟩⟩

omit [Fintype V] in
theorem bounded_ordinal_edge_pullback (L : List V) (d : V) (hN : L.Nodup)
    (U : Finset (ℕ×ℕ)) (hU : ∀ e∈U,e.1<L.length ∧ e.2<L.length) :
    let f : Fin L.length→V:=fun i=>L.getD i.val d
    readEnumerationPairs f (U.image (Prod.map (fun j=>L.getD j d) (fun j=>L.getD j d)))=
      finiteOrdinalPairs L.length U := by
  rw [←finite_ordinal_pairs_exact_image L.length U (fun j=>L.getD j d) hU]
  exact read_enumeration_exact_pullback _ _ (getD_fin_of_nodup_injective L d hN)

set_option maxHeartbeats 900000 in
theorem true_critical_visible_edges_bounded
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W r n : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : trueOrderedOrdinalInvariant G T W r d h) (hEarly : h.length+n≤r)
    (hCap : ∀ x,(hostHits G x (orderedFineCursor G T W h).state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(pathLaw (orderedTrueKernel G T W) h n).mass w) :
    let L := chronologicalOrderedBirths (finalHistory n h w)
    let g := actualLateMaskMarkSet G W r 0 0 d
    ∀ e∈ordinalObservedEdges W r n (h.map Prod.fst) (chronologicalMarkedReadout g n h w),
      e.1<L.length ∧ e.2<L.length := by
  induction n generalizing h with
  | zero => simp [ordinalObservedEdges]
  | succ n ih =>
    obtain ⟨a,w⟩:=w
    let K := orderedTrueKernel G T W
    change 0<(K h).mass a*(pathLaw K (a::h) n).mass w at hw
    have h1 := pos_of_mul_pos_left hw ((pathLaw K (a::h) n).nonneg _)
    have h2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    obtain ⟨hS,hIN⟩:=true_ordered_ordinal_step G T W r d h hI (by omega) hCap a h1
    have hU := ordered_advance_unseen_subset G (orderedFineCursor G T W h) W a.2
    have hCN (x : V) : (hostHits G x (orderedFineCursor G T W (a::h)).state.unseen).card≤W+2 :=
      (card_le_card (filter_subset_filter _ hU)).trans (hCap _)
    have hL : (a::h).length+n≤r := by simp only [List.length_cons]; omega
    have hBound := true_ordinal_row_pairs_bounded G T W r d h hI hS
    have hLast := ih (a::h) hIN hL hCN w h2
    simp only [chronological_marked_readout_succ,ordinalObservedEdges]
    intro e he
    rcases mem_union.mp he with he1|he
    · obtain ⟨Z,hZ⟩:=ordered_history_birth_append n (a::h) w
      have hh := hBound e he1
      change e.1<(chronologicalOrderedBirths (finalHistory n (a::h) w)).length ∧
        e.2<(chronologicalOrderedBirths (finalHistory n (a::h) w)).length
      rw [hZ,List.length_append]
      exact ⟨hh.1.trans_le (Nat.le_add_right _ _),hh.2.trans_le (Nat.le_add_right _ _)⟩
    · exact hLast e he

omit [Fintype V] in
theorem reference_critical_visible_edges_bounded (R : Finset V) (W k n : ℕ)
    (hW : R.card≤W+2) (hK : k+n≤R.card) (d : V) (x : Finset V→Bool) :
    let C := physicalReferenceCountStep R W
    let D := fun j y=>refMacroActualMarks R W d y j
    let L := refMacroDiscovered R x (k+n)
    ∀ e∈ordinalObservedEdges W R.card n (referenceGraphHistory C k x)
      (referenceGraphReportPath C n k x,referenceGraphReportPath D n k x),
      e.1<L.length ∧ e.2<L.length := by
  induction n generalizing k with
  | zero => simp [ordinalObservedEdges]
  | succ n ih =>
    have hk : k<R.card := by omega
    have hp := ref_macro_ordinal_row_pairs_bounded R W hW d x k hk
    have hn : k+1+n≤R.card := by omega
    have hh := ih (k+1) hn
    dsimp only
    intro e he
    rcases mem_union.mp he with hz|hz
    · obtain ⟨Z,hZ⟩:=ref_macro_discovery_suffix R x (k+1) (k+(n+1)) (by omega)
      have h := hp e hz
      change e.1<(refMacroDiscovered R x (k+(n+1))).length ∧ e.2<(refMacroDiscovered R x (k+(n+1))).length
      rw [hZ,List.length_append]
      exact ⟨h.1.trans_le (Nat.le_add_right _ _),h.2.trans_le (Nat.le_add_right _ _)⟩
    · have h := hh e hz
      simpa only [show k+1+n=k+(n+1) by omega] using h

#print axioms true_critical_visible_edges_bounded
#print axioms reference_critical_visible_edges_bounded
end
end JSP960.CriticalQuery.FixedSample
