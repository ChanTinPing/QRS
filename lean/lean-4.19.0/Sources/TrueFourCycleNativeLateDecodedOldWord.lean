module

public import TrueFourCycleNativeCanonicalPortWord
public import TrueFourCycleNativeRetainedCoreClosure
public import BookJointSurvivalCappedCode
@[expose] public section

/-! The retained physical birth rows, not the full stopped
transcript, recover every selected old private word. Different
actual pre-crossing histories with the same decoded labelled
forest therefore require no additional enumeration of old words. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {m k : ℕ} {os : List Offer}

def retainedPhysicalBirthRows (L : BirthLog m) (M : Finset Edge) : Finset (ℕ×Edge) :=
  (L.retainedBirths M).image (fun i=>(L.label i,L.pivot i))

theorem decoded_chart_recovers_retained_physical_birth_rows
    (L : BirthLog m) (M : Finset Edge) (F : LabelledPlane (Edge⊕Fin m))
    (hF : ∀ r p,(r,p)∈F.entries none ↔
      r∈(L.bipartiteRetention M).nodes ∧ L.bipartiteParent r=p) :
    (F.mapNodes L.visibleShapeNode).visibleBirthList.toFinset=retainedPhysicalBirthRows L M := by
  ext a
  rw [List.mem_toFinset,L.visibleBirthList_mem M F hF]
  exact Finset.mem_image.symm

theorem physical_birth_by_row_has_two_born_resources
    (L : BirthLog m) (i : Fin m) (e : Edge) (h :
      e∈({edge (L.label i) (L.pivot i).1,edge (L.label i) (L.pivot i).2}:Finset Edge)) :
    ∃ b,L.bornEdge i b=e := by
  rcases le_total (L.parent i false) (L.parent i true) with hC|hC
  · rw [BirthLog.pivot,edge_of_le hC] at h
    rcases Finset.mem_insert.mp h with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,(Finset.mem_singleton.mp h).symm⟩
  · rw [BirthLog.pivot,edge_comm (L.parent i false),edge_of_le hC] at h
    rcases Finset.mem_insert.mp h with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,(Finset.mem_singleton.mp h).symm⟩

theorem physical_born_resource_is_one_of_row_spokes
    (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.bornEdge i b∈({edge (L.label i) (L.pivot i).1,edge (L.label i) (L.pivot i).2}:Finset Edge) := by
  rcases le_total (L.parent i false) (L.parent i true) with hC|hC
  · rw [BirthLog.pivot,edge_of_le hC]
    cases b <;> simp [BirthLog.bornEdge]
  · rw [BirthLog.pivot,edge_comm (L.parent i false),edge_of_le hC]
    cases b <;> simp [BirthLog.bornEdge]

theorem row_eq_implies_birth_faces_eq (L : BirthLog m) (M : BirthLog k)
    (i : Fin m) (j : Fin k) (he : (L.label i,L.pivot i)=(M.label j,M.pivot j)) :
    L.birthVertices i=M.birthVertices j := by
  have hℓ : L.label i=M.label j := congrArg Prod.fst he
  have hP : L.pivot i=M.pivot j := congrArg Prod.snd he
  have hF {s : ℕ} (D : BirthLog s) (a : Fin s) :
      D.birthVertices a=insert (D.label a) (edgeEnds (D.pivot a)) := by
    simp [BirthLog.birthVertices,BirthLog.pivot,edgeEnds_edge]
  rw [hF,hF,hℓ,hP]

set_option maxHeartbeats 2300000 in
theorem retained_registered_old_words_agree_across_charts
    (L : BirthLog m) (K : BirthLog k) (A C : Finset Edge) (ban : Finset Offer)
    (hSeed : L.seed=K.seed) (hRows : retainedPhysicalBirthRows L A=retainedPhysicalBirthRows K C)
    (e f : Edge) (w z : List (OfferType (trimOffers os ban)))
    (hW : RegisteredPortWord L ban e w) (hZ : RegisteredPortWord K ban f z)
    (hRet : e∈L.asResourceForest.retain A) (he : e=f) :
    w=z := by
  classical
  induction hW generalizing f z with
  | @root b hb =>
    cases hZ with
    | root => rfl
    | born j c u _ _ =>
      exact (K.bornEdge_not_seed j c (he ▸ hSeed ▸ hb)).elim
  | @born i b U w hU hRec IH =>
    cases hZ with
    | root hb =>
      exact (L.bornEdge_not_seed i b (he.symm ▸ hSeed.symm ▸ hb)).elim
    | @born j c V z hV hR =>
      have hi : i∈L.retainedBirths A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩
      have hi' : (L.label i,L.pivot i)∈retainedPhysicalBirthRows L A :=
        Finset.mem_image.mpr ⟨i,hi,rfl⟩
      obtain ⟨j',_,hj'⟩ := Finset.mem_image.mp (hRows ▸ hi')
      have hResp := physical_born_resource_is_one_of_row_spokes L i b
      have hCo : (L.label i,L.pivot i)=(K.label j',K.pivot j') := hj'.symm
      rw [show L.label i=K.label j' from congrArg Prod.fst hCo,
        show L.pivot i=K.pivot j' from congrArg Prod.snd hCo] at hResp
      obtain ⟨d,hd⟩ := physical_birth_by_row_has_two_born_resources K j' _ hResp
      have hJ : (j',d)=(j,c) := K.birth_code_injective (hd.trans he)
      have hj : j'=j := congrArg Prod.fst hJ
      subst j'
      have hva : U=V := Subtype.ext (offer_eq_of_verts_eq
        (hU.trans ((row_eq_implies_birth_faces_eq L K i j hCo).trans hV.symm)))
      have hpEq : L.pivot i=K.pivot j := congrArg Prod.snd hCo
      have hNext : L.pivot i∈L.asResourceForest.retain A :=
        L.asResourceForest.retain_closed A _ hRet _ (L.resourceParent_birth i b)
      exact congrArg₂ List.cons hva (IH _ _ hR hNext hpEq)

theorem decoded_same_retained_forest_fixes_actual_old_word
    (L : BirthLog m) (K : BirthLog k) (A C : Finset Edge) (ban : Finset Offer)
    (F : LabelledPlane (Edge⊕Fin m)) (G : LabelledPlane (Edge⊕Fin k))
    (hF : ∀ r p,(r,p)∈F.entries none ↔
      r∈(L.bipartiteRetention A).nodes ∧ L.bipartiteParent r=p)
    (hG : ∀ r p,(r,p)∈G.entries none ↔
      r∈(K.bipartiteRetention C).nodes ∧ K.bipartiteParent r=p)
    (hDec : F.mapNodes L.visibleShapeNode=G.mapNodes K.visibleShapeNode)
    (hSeed : L.seed=K.seed) (e : Edge) (w z : List (OfferType (trimOffers os ban)))
    (hW : RegisteredPortWord L ban e w) (hZ : RegisteredPortWord K ban e z)
    (hRet : e∈L.asResourceForest.retain A) :
    w=z := by
  have h1 := decoded_chart_recovers_retained_physical_birth_rows L A F hF
  have h2 := decoded_chart_recovers_retained_physical_birth_rows K C G hG
  have hR : retainedPhysicalBirthRows L A=retainedPhysicalBirthRows K C :=
    h1.symm.trans (hDec ▸ h2)
  exact retained_registered_old_words_agree_across_charts L K A C ban hSeed hR e e w z hW hZ hRet rfl

theorem decoded_pre_crossing_forest_supplies_exact_induced_old_core
    (L : BirthLog m) (A : Finset Edge) (F : LabelledPlane (Edge⊕Fin m)) (hClean : L.extra=∅)
    (hF : ∀ r p,(r,p)∈F.entries none ↔
      r∈(L.bipartiteRetention A).nodes ∧ L.bipartiteParent r=p) :
    let G := F.mapNodes L.visibleShapeNode
    within (L.initial∪(G.visibleBirthList.map Prod.fst).toFinset) L.host =
      G.decodedScaffold L.seed ∅ := by
  intro G
  unfold G
  rw [L.visible_label_set A F hF,L.decodedScaffold_eq A F ∅ hF]
  have hh := actual_retained_ancestry_preplants_induced L A hClean
  simpa only [preplantRetainedSeen,preplantRetainedPairs,BirthLog.scaffold,
    BirthLog.selectedBirthResources,Finset.union_empty] using hh

end
end JSP960.TrueFourCycle
