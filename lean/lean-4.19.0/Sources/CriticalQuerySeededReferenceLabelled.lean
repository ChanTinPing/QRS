module

public import CriticalQuerySeededReferenceOrdinal
public import CriticalQueryTrueResidualForestNativeCorePlantedCanvasExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

def seededOrderedOf (U : Finset (Finset V)) : Finset (V×V) :=
  U.biUnion (fun e=>(e×ˢe).filter (fun a=>a.1≠a.2))

theorem seeded_ordered_union (A B : Finset (Finset V)) :
    seededOrderedOf (A∪B)=seededOrderedOf A∪seededOrderedOf B := by
  unfold seededOrderedOf
  ext e
  simp only [mem_biUnion,mem_union]
  aesop

theorem seeded_ordered_unorder (A : Finset (V×V))
    (hDistinct : ∀ e∈A,e.1≠e.2) :
    seededOrderedOf (seededUnorder A)=symmetrizeOrderedPairs A := by
  ext e
  rcases e with ⟨u,v⟩
  simp only [seededOrderedOf,mem_biUnion,seededUnorder,mem_image,mem_filter,mem_product,
    symmetrizeOrderedPairs,mem_union]
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,ha,rfl⟩,⟨hu,hv⟩,hne⟩
    have hu' : u=a∨u=b := by simpa using hu
    have hv' : v=a∨v=b := by simpa using hv
    rcases hu' with hu0|hu1 <;> rcases hv' with hv0|hv1
    · exact (hne (hu0.trans hv0.symm)).elim
    · have he : (u,v)=(a,b) := Prod.ext hu0 hv1
      exact Or.inl (he.symm ▸ ha)
    · exact Or.inr ⟨(a,b),ha,Prod.ext hu1.symm hv0.symm⟩
    · exact (hne (hu1.trans hv1.symm)).elim
  · rintro (he|⟨⟨a,b⟩,he,hab⟩)
    · exact ⟨{u,v},⟨(u,v),he,rfl⟩,by simp,hDistinct (u,v) he⟩
    · change (b,a)=(u,v) at hab
      cases hab
      exact ⟨{v,u},⟨(v,u),he,rfl⟩,by simp,(hDistinct (v,u) he).symm⟩

omit [DecidableEq V] in
theorem seeded_reference_frame_from_graph_tape (W s : ℕ) (out : ℕ→(Finset V→Bool)→IntegerAction W)
    (H : ℕ) (x : Finset V→Bool) :
    forestPlantedOrdinalFromTape s W H (referenceGraphReportPath out H 0 x)=
      nativePGWFrame s W (referenceGraphHistory out H x) := by
  have hh : ∀ n k : ℕ,finalHistory n (referenceGraphHistory out k x)
      (referenceGraphReportPath out n k x)=referenceGraphHistory out (k+n) x := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      change finalHistory n (referenceGraphHistory out (k+1) x) (referenceGraphReportPath out n (k+1) x)=_
      rw [ih,show k+1+n=k+(n+1) by omega]
  change forestPlantedOrdinalDecode s ((finalHistory H [] (referenceGraphReportPath out H 0 x)).reverse.map (Option.map Fin.val))=
    forestPlantedOrdinalDecode s ((referenceGraphHistory out H x).reverse.map (Option.map Fin.val))
  rw [show finalHistory H [] (referenceGraphReportPath out H 0 x)=referenceGraphHistory out H x by
    simpa only [referenceGraphHistory,zero_add] using hh H 0]

set_option maxHeartbeats 1200000 in
theorem seeded_reference_closed_labelled_canvas {r : ℕ} (roots : List (Fin r))
    (hND : roots.Nodup) (T W H : ℕ) (hW : r≤W+2) (x : Finset (Fin r)→Bool)
    (d : Fin r) (Z : Finset (Finset (Fin r))) (seed : Finset (ℕ×ℕ))
    (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (hSeedIdx : ∀ e∈seed,e.1<roots.length∧e.2<roots.length)
    (hSeed : forestPlantedMapPairs roots d seed=seededOrderedOf (Z.filter (fun e=>x e=true)))
    (hNo : ∀ e∈seededReferenceUnreadEdges univ roots (seededReferenceCapGate T) H x Z,x e=false) :
    let g := seededReferenceCapGate (V:=Fin r) T
    let s := seededReferenceState univ roots g x H
    let C := forestPlantedCoreCanvas r W H seed roots.length
      (referenceGraphReportPath (seededReferenceCountStep univ roots g W) H 0 x)
    ∃ hr : s.found.card≤r,
      forestPlantedCoreCanvasRelabel C=
        mapLaw (uniformlyRelabelPairs (seededOrderedOf (seededReferenceInducedEdges univ roots g H x)))
          (fun E=>some (⟨s.found.card,Nat.lt_succ_of_le hr⟩,E)) := by
  intro g s C
  let L := seededReferenceDiscovery univ roots g x H
  let h := referenceGraphHistory (seededReferenceCountStep univ roots g W) H x
  let D := nativePGWFrame roots.length W h
  have hR : roots.toFinset⊆(univ : Finset (Fin r)) := subset_univ _
  have hW' : (univ : Finset (Fin r)).card≤W+2 := by simpa using hW
  obtain ⟨hN,hF,_,B,hB⟩ := seeded_reference_discovery_invariant univ roots hR hND g x H
  obtain ⟨hLen,_,hOrd,hParent⟩ := seeded_reference_ordinal_parent_decode univ roots hR hND T W hW' x H d
  change L.Nodup at hN
  change L.toFinset=s.found at hF
  have hB' : L=roots++B := hB.symm

  change D.known=L.length at hLen
  have hCard : D.known=s.found.card := by rw [hLen,←hF,List.toFinset_card_of_nodup hN]
  have hr : s.found.card≤r := (card_le_card (subset_univ _)).trans_eq (by simp)
  have hD : D.known≤r := hCard ▸ hr
  let P := forestPlantedDecoratedOrdinalPairs seed D
  have hAll (e : ℕ×ℕ) (he : e∈seed∪symmetrizeOrderedPairs D.parentPairs) : e.1<D.known∧e.2<D.known := by
    rw [hLen]
    rcases mem_union.mp he with hs|hp
    · obtain ⟨hi,hj⟩ := hSeedIdx e hs
      rw [hB',List.length_append]
      exact ⟨hi.trans_le (Nat.le_add_right _ _),hj.trans_le (Nat.le_add_right _ _)⟩
    · rcases mem_union.mp hp with hp|hp
      · exact hOrd e hp
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        exact (hOrd a ha).symm
  have hParNe (e : Fin r×Fin r) (he : e∈forestPlantedMapPairs L d D.parentPairs) : e.1≠e.2 := by
    have hp : ({e.1,e.2}:Finset (Fin r))∈seededReferenceParentSet univ roots g x H := by
      rw [←hParent]
      exact mem_image_of_mem _ he
    have ht := (seeded_reference_positive_exact_parent univ roots hR hND g x H _).mpr hp
    have hh := (seeded_reference_positive_edge_discovered univ (seededReferenceStart roots) x _ _ ht).1
    intro hEq
    have hn : ({e.1,e.2}:Finset (Fin r)).card=1 := by simp [hEq]
    omega
  have hPair : P.image (Prod.map (fun i=>L.getD i.val d) (fun i=>L.getD i.val d))=
      seededOrderedOf (seededReferenceInducedEdges univ roots g H x) := by
    unfold P forestPlantedDecoratedOrdinalPairs
    rw [finite_ordinal_pairs_exact_image D.known _ (fun i=>L.getD i d) hAll,image_union,image_pair_labels_symmetrize]
    change forestPlantedMapPairs L d seed∪symmetrizeOrderedPairs (forestPlantedMapPairs L d D.parentPairs)=_
    rw [←seeded_ordered_unorder _ hParNe,hParent,
      seeded_reference_induced_edges_exact univ roots hR hND g H x Z hZ hNo,seeded_ordered_union]
    have hSeed' := forest_planted_ordinal_extend_old roots B d seed hSeedIdx
    rw [hB',hSeed',hSeed]
  let f : Fin D.known↪Fin r := ⟨fun i=>L.getD i.val d,fun i j hij=>by
    have hi : i.val<L.length := hLen ▸ i.isLt
    have hj : j.val<L.length := hLen ▸ j.isLt
    have he : L.getD (⟨i.val,hi⟩ : Fin L.length).val d=L.getD (⟨j.val,hj⟩ : Fin L.length).val d := hij
    exact Fin.ext (congrArg (fun i : Fin L.length=>i.val) (getD_fin_of_nodup_injective L d hN he))⟩
  have hF' : forestPlaceOrdinalPairs P f=seededOrderedOf (seededReferenceInducedEdges univ roots g H x) := hPair
  have hC : C=nativeCanvasLift hD P := by
    unfold C forestPlantedCoreCanvas
    rw [seeded_reference_frame_from_graph_tape]
    exact dite_eq_left hD
  let : Fintype (Fin D.known↪Fin r) := Fintype.ofFinite _
  let : Nonempty (Fin D.known↪Fin r) := ⟨Fin.castLEEmb hD⟩
  refine ⟨hr,?_⟩
  rw [hC,forest_planted_canvas_lift_relabel hD,
    forest_uniform_label_decoration_placement P (Fin.castLEEmb hD),
    ←forest_uniform_label_decoration_placement P f,hF']
  congr 1
  funext E
  congr 2
  exact Fin.ext hCard

#print axioms seeded_reference_closed_labelled_canvas
end
end JSP960.CriticalQuery.FixedSample
