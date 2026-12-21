module

public import CriticalQueryTrueResidualForestActualRosterERChart
public import CriticalQueryActualLateNativeReferenceClosedCore
public import CriticalQueryActualLateNativeCyclicKeyFibre
public import CriticalQueryActualLateNativeCoreAcyclic
public import CriticalQueryActualLateNativeTFLabels
@[expose] public section

/-! Genuine (TF ER) natural key with an acyclic complement is exactly
the fixed closed edge pins and the same acyclicity event on unopened
local coordinates. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

def nativeReferenceCycleBitsRead (r : ℕ) (x : Finset (Fin r)→Bool) : Finset (Fin r×Fin r) :=
  literalInducedPairs (referenceRosterGraph univ x) univ

def nativeCycleOutsideAcyclic (r : ℕ) (C : NativeLabelledCycleBlock r)
    (F : Finset (Fin r×Fin r)) : Prop :=
  ((nativeGraphOfPairs F).comap (Subtype.val : ↥((univ : Finset (Fin r))\C.1)→Fin r)).IsAcyclic

theorem native_reference_cycle_pairs_mem (r : ℕ) (x : Finset (Fin r)→Bool) (a b : Fin r) :
    (a,b)∈nativeReferenceCycleBitsRead r x↔a≠b ∧ x {a,b}=true := by
  unfold nativeReferenceCycleBitsRead literalInducedPairs referenceRosterGraph
  simp

theorem native_reference_cycle_pairs_well_formed (r : ℕ) (x : Finset (Fin r)→Bool) :
    nativePairsWellFormed (nativeReferenceCycleBitsRead r x) :=
  native_well_formed_literal_pairs _ univ

theorem native_reference_cycle_pair_graph (r : ℕ) (x : Finset (Fin r)→Bool) :
    nativeGraphOfPairs (nativeReferenceCycleBitsRead r x)=referenceRosterGraph univ x := by
  ext a b
  change (_∧_∧_)↔(_∧_∧_∧_)
  rw [native_reference_cycle_pairs_mem,native_reference_cycle_pairs_mem]
  rw [pair_comm b a]
  simp only [mem_univ,true_and]
  exact ⟨fun h=>h.2.1,fun h=>⟨h.1,h,h.1.symm,h.2⟩⟩

theorem native_reference_cycle_outside_A (r : ℕ) (C : NativeLabelledCycleBlock r)
    (x : Finset (Fin r)→Bool) :
    nativeCycleOutsideAcyclic r C (nativeReferenceCycleBitsRead r x)↔
    (forestRosterBitGraph (univ\C.1) (fun e=>x e.val)).IsAcyclic := by
  unfold nativeCycleOutsideAcyclic forestRosterBitGraph
  rw [native_reference_cycle_pair_graph]
  apply iff_of_eq
  apply congrArg SimpleGraph.IsAcyclic
  ext a b
  simp only [SimpleGraph.comap_adj]
  simp only [referenceRosterGraph,mem_univ,true_and,a.property,b.property]
  by_cases he : a.val=b.val
  · simp [he]
  · have h : ({a.val,b.val} : Finset (Fin r))∈(univ\C.1).powersetCard 2 := mem_powersetCard.mpr
      ⟨by simp [insert_subset,a.property,b.property],by simp [he]⟩
    have hE := native_extend_roster_matches_edge_bits _ x _ h
    refine and_congr_right (fun _ => iff_of_eq (congrArg (fun B=>B=true) ?_))
    convert hE using 4

set_option maxHeartbeats 2800000 in
theorem native_cycle_block_closed_pins_iff
    (r : ℕ) (K : Finset ℕ) (w x : Finset (Fin r)→Bool) :
    let E := nativeReferenceCycleBitsRead r w
    let F := nativeReferenceCycleBitsRead r x
    let C := nativeLabelledCycleKey r K E
    NativeCycleBlockClosed r C F↔native_reference_closed_pins univ C.1 w (fun e=>x e.val) := by
  classical
  intro E F C
  have hE := native_labelled_cycle_key_closed r K E (native_reference_cycle_pairs_well_formed r w)
  have hTest
      (h : NativeCycleBlockClosed r C F) (a b : Fin r) (hPos : a∈C.1∨b∈C.1) :
      (a,b)∈F↔(a,b)∈E :=
    ⟨fun hf=>hE.1 (h.2.2 _ hf hPos),fun he=>h.1 (hE.2.2 _ he hPos)⟩
  constructor
  · intro h e he
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    have hPos : a∈C.1∨b∈C.1 := by
      by_contra h
      have hh : e.val∈nativeCoreHoleEdges univ C.1 := by
        rw [heq]
        refine mem_powersetCard.mpr ⟨?_,by simp [hab]⟩
        simp [insert_subset,(not_or.mp h).1,(not_or.mp h).2]
      exact e.property hh
    have hh := hTest h a b hPos
    change (a,b)∈nativeReferenceCycleBitsRead r x↔(a,b)∈nativeReferenceCycleBitsRead r w at hh
    rw [native_reference_cycle_pairs_mem,native_reference_cycle_pairs_mem,and_iff_right hab,and_iff_right hab] at hh
    change x e.val=w e.val
    rw [heq]
    exact Bool.eq_iff_iff.mpr hh
  · intro hh
    have hSame (a b : Fin r) (h0 : a∈C.1∨b∈C.1) :
        (a,b)∈F↔(a,b)∈E := by
      change (a,b)∈nativeReferenceCycleBitsRead r x↔(a,b)∈nativeReferenceCycleBitsRead r w
      rw [native_reference_cycle_pairs_mem,native_reference_cycle_pairs_mem]
      by_cases h1 : a=b
      · simp [h1]
      · have hnot : ({a,b} : Finset (Fin r))∉nativeCoreHoleEdges univ C.1 := by
          intro hm
          have hi := (mem_powersetCard.mp hm).1
          rcases h0 with ha|hb
          · exact (mem_sdiff.mp (hi (mem_insert_self a {b}))).2 ha
          · exact (mem_sdiff.mp (hi (mem_insert_of_mem (mem_singleton_self b)))).2 hb
        have htwo : ({a,b} : Finset (Fin r))∈(univ : Finset (Fin r)).powersetCard 2 :=
          mem_powersetCard.mpr ⟨subset_univ _,by simp [h1]⟩
        have h := hh ⟨_,hnot⟩ htwo
        rw [show x {a,b}=w {a,b} from h]
    refine ⟨fun e he=>(hSame e.1 e.2 (Or.inl (hE.2.1 e he).1)).mpr (hE.1 he),hE.2.1,?_⟩
    exact fun e he h=>hE.2.2 e ((hSame e.1 e.2 h).mp he) h

set_option maxHeartbeats 2200000 in
theorem native_reference_acyclic_key_fibre_bits
    (r : ℕ) (K : Finset ℕ) (w x : Finset (Fin r)→Bool) :
    let E := nativeReferenceCycleBitsRead r w
    let F := nativeReferenceCycleBitsRead r x
    let C := nativeLabelledCycleKey r K E
    (nativeLabelledCycleKey r K F=C ∧ nativeCycleOutsideAcyclic r C F)↔
    (native_reference_closed_pins univ C.1 w (fun e=>x e.val) ∧
      (forestRosterBitGraph (univ\C.1) (fun e=>x e.val)).IsAcyclic) := by
  classical
  intro E F C
  have hP : NativeCycleBlockClosed r C F↔native_reference_closed_pins univ C.1 w (fun e=>x e.val) :=
    native_cycle_block_closed_pins_iff r K w x
  have hR : nativeCycleOutsideAcyclic r C F↔(forestRosterBitGraph (univ\C.1) (fun e=>x e.val)).IsAcyclic :=
    native_reference_cycle_outside_A r C x
  have hKey := native_labelled_cyclic_key_fibre_characterization r K E F
    (native_reference_cycle_pairs_well_formed r w) (native_reference_cycle_pairs_well_formed r x)
  dsimp only at hKey
  change nativeLabelledCycleKey r K F=C↔_ at hKey
  constructor
  · intro h
    exact ⟨hP.mp (hKey.mp h.1).1,hR.mp h.2⟩
  · intro h
    refine ⟨hKey.mpr ⟨hP.mpr h.1,?_⟩,hR.mpr h.2⟩
    intro D hD hSub
    have hd : D∈(forestCoreCatalogLengths (nativeGraphOfPairs F) K).filter (fun D=>D⊆univ\C.1) :=
      mem_filter.mpr ⟨hD,hSub⟩
    rw [←forest_core_catalog_hole_map] at hd
    obtain ⟨H,hH,_⟩ := mem_map.mp hd
    exact native_acyclic_has_no_chordless_support _ H (hR.mpr h.2) (mem_filter.mp hH).2.2

#print axioms native_reference_acyclic_key_fibre_bits
end
end JSP960.CriticalQuery.FixedSample

