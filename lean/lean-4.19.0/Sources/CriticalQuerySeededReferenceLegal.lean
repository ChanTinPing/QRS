module

public import CriticalQuerySeededReferenceCompletion
public import CriticalQuerySeededReferenceLabelled
public import CriticalQueryActualLateNativeCyclicPGWCanonical
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000 in
theorem seeded_reference_small_reach_legal {r : ℕ} (roots : List (Fin r)) (hND : roots.Nodup)
    (T W H : ℕ) (hW : r≤W+2) (hHT : H≤T) (x : Finset (Fin r)→Bool) (d : Fin r)
    (hReach : (seededReferenceReachSet univ roots.toFinset x).card≤H) :
    nativeCyclicCanonicalForestLegal r W H roots.length
      (referenceGraphReportPath (seededReferenceCountStep univ roots (seededReferenceCapGate T) W) H 0 x) := by
  let R : Finset (Fin r) := univ
  let g := seededReferenceCapGate (V:=Fin r) T
  let f := seededReferenceCountStep R roots g W
  let S (i : ℕ) := seededReferenceState R roots g x i
  let hist (i : ℕ) := referenceGraphHistory f i x
  let L := seededReferenceDiscovery R roots g x H
  let D := nativePGWFrame roots.length W (hist H)
  let w := referenceGraphReportPath f H 0 x
  have hW' : R.card≤W+2 := by simpa [R]
  have hSub : roots.toFinset⊆R := subset_univ _
  have hSize (k : ℕ) : (S k).found.card≤H :=
    (card_le_card (seeded_reference_found_subset_reach R roots hSub hND g x k)).trans hReach
  have hStep (k : ℕ) :
      match f k x with
      | none=>forestPlantedVisibleWidth roots.length W (hist k)=0
      | some a=>0<forestPlantedVisibleWidth roots.length W (hist k)∧a.val<W+2 := by
    have hG : g (S k) := (hSize k).trans hHT
    have hw := (seededReference_count_calendar R roots hSub hND T W hW' x k).2 hG
    change forestPlantedVisibleWidth roots.length W (hist k)=(S k).queue.length at hw
    change (match (if g (S k) then physicalReferenceIntegerCount R W (S k) x else none) with
      | none=>forestPlantedVisibleWidth roots.length W (hist k)=0
      | some a=>0<forestPlantedVisibleWidth roots.length W (hist k)∧a.val<W+2)
    rw [ite_eq_left hG,hw]
    cases hQ : (S k).queue with
    | nil => simp [hQ,physicalReferenceIntegerCount]
    | cons v Q =>
      simp only [physicalReferenceIntegerCount,hQ,List.head?_cons,Option.map_some,List.length_cons,
        Nat.zero_lt_succ,true_and]
      have hs := seededReferenceState_clean R roots hSub hND g x k
      have hv : v∈(S k).found := by
        change v∈(seededReferenceState R roots g x k).found
        rw [hs.all]
        have hm : v∈(S k).queue.toFinset := by rw [hQ]; simp
        exact mem_union_right _ hm
      have hp : 0<(S k).found.card := card_pos.mpr ⟨v,hv⟩
      have hF : ((R\(S k).found).filter (fun u=>x {v,u}=true)).card≤R.card-(S k).found.card := by
        exact (card_le_card (filter_subset _ _)).trans_eq (card_sdiff_of_subset hs.found)
      change min (W+2) ((R\(S k).found).filter (fun u=>x {v,u}=true)).card<W+2
      exact (min_le_right _ _).trans_lt (by omega)
  have hGood (n k : ℕ) : nativePgwLiteralTapeGood roots.length W (hist k) n
      (referenceGraphReportPath f n k x) := by
    induction n generalizing k with
    | zero => trivial
    | succ n ih =>
      refine ⟨hStep k,?_⟩
      exact ih (k+1)
  have hQ := seeded_reference_small_reach_finishes R roots hSub hND T H hHT x hReach
  obtain ⟨hN,hF,hDrop,_⟩ := seeded_reference_discovery_invariant R roots hSub hND g x H
  obtain ⟨hK,hP,_,_⟩ := seeded_reference_ordinal_parent_decode R roots hSub hND T W hW' x H d
  change D.known=L.length at hK
  change D.processed=(S H).processed.card at hP
  change L.Nodup at hN
  change L.toFinset=(S H).found at hF
  have hCard : D.known=(S H).found.card := by rw [hK,←hF,List.toFinset_card_of_nodup hN]
  have hEq : (S H).found=(S H).processed := by
    have h := (seededReferenceState_clean R roots hSub hND g x H).all
    change (S H).found=(S H).processed∪(S H).queue.toFinset at h
    change (S H).queue=[] at hQ
    simpa only [hQ,List.toFinset_nil,union_empty] using h
  change nativeCyclicCanonicalForestLegal r W H roots.length w
  unfold nativeCyclicCanonicalForestLegal
  have hD : forestPlantedOrdinalFromTape roots.length W H w=D :=
    seeded_reference_frame_from_graph_tape W roots.length f H x
  rw [hD]
  dsimp only
  rw [hP,hCard,hEq]
  have hR : (S H).processed.card≤r := (card_le_card (subset_univ _)).trans_eq (by simp)
  exact ⟨hGood H 0,rfl,hR,hEq ▸ hSize H⟩

#print axioms seeded_reference_small_reach_legal
end
end JSP960.CriticalQuery.FixedSample
