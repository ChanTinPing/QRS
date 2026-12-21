module

public import BookJointSurvivalCappedDictionary
@[expose] public section

/-! Variable mark budget for a pre-crossing certificate. The old extra
count can be zero while the selected crossing star introduces many
marked old endpoints. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

abbrev ParameterizedShapeCode (n r b j c : ℕ) :=
  (Fin (2*(3*b+c)) → Option Bool) ×
  (Fin b → Fin n) ×
  (Fin (3*b+c) → Option Bool) ×
  (Fin c → Option (Fin (r+j))) ×
  (Fin (2*j) → Fin (2*r+b)) ×
  (Fin c → Option (Fin (r+2*b+j)))

theorem parameterized_shape_code_card (n r b j c : ℕ) :
    Fintype.card (ParameterizedShapeCode n r b j c) =
      27^(3*b+c) * n^b * (r+j+1)^c * (2*r+b)^(2*j) * (r+2*b+j+1)^c := by
  simp only [ParameterizedShapeCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_option,Fintype.card_bool]
  rw [show (2 : ℕ)+1=3 by decide,pow_mul,show (3 : ℕ)^2 = 9 by decide,
    show (27 : ℕ) = 9*3 by decide,mul_pow]
  ring

theorem BirthLog.retainedBirths_mono_marks {m : ℕ} (L : BirthLog m) {A B : Finset Edge}
    (h : A ⊆ B) : L.retainedBirths A ⊆ L.retainedBirths B := by
  classical
  intro i hi
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,L.asResourceForest.retain_mono_marks h ha⟩

theorem BirthLog.ordinary_marks_on_scaffold {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (hM : M ⊆ L.ordinary) :
    M ⊆ L.scaffold (L.retainedBirths M) L.extra := by
  classical
  intro e he
  rcases Finset.mem_union.mp (hM he) with hS | hB
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hS)
  · obtain ⟨⟨i,b⟩,_,h⟩ := Finset.mem_image.mp hB
    change L.bornEdge i b = e at h
    subst e
    have hRet := L.ordinary_mark_retained M he (L.bornEdge_ordinary i b)
    have hi : i ∈ L.retainedBirths M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩))

noncomputable def decodeParameterizedShape {n r b j c : ℕ}
    (seed : Finset Edge) (initial : Finset ℕ) (code : ParameterizedShapeCode n r b j c) :
    Option (LabelledPlane PhysicalShapeNode × Finset Edge × Finset Edge) := do
  let (shape,newborn,role,root,corner,mark) := code
  let ls := List.ofFn newborn
  let labels := initial ∪ (ls.map Fin.val).toFinset
  let extras := cornersToEdges (fun ij => dictionaryRead labels 0 (corner (cornerEquiv j ij)))
  let ws : ShapeStreams (Fin n) (Fin (r+j)) :=
    ⟨ls,readBoundedList root,readBoundedList role⟩
  let (F,_) ← shapeRead (physicalShapeStep Fin.val (dictionaryRead (seed ∪ extras) (0,0)))
    (readShortPlane shape) none ws
  let scaffold := F.decodedScaffold seed extras
  let marks := ((readBoundedList mark).map (dictionaryRead scaffold (0,0))).toFinset
  pure (F,extras,marks)

set_option maxHeartbeats 900000 in
theorem BirthLog.actual_parameterized_shape {m n : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (M : Finset Edge) (c : ℕ) (hMOrd : M ⊆ L.ordinary) (hMc : M.card ≤ c)
    (hMSub : L.repairMarks offers ⊆ M)
    (hLabel : ∀ i, L.label i < n) (hInitial : L.initial.card ≤ 2*L.seed.card)
    (hRootPos : 0 < L.seed.card+L.extra.card) :
    let r := L.seed.card
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    ∃ (F : LabelledPlane (Edge ⊕ Fin m)) (code : ParameterizedShapeCode n r b j c),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) ∧
      decodeParameterizedShape L.seed L.initial code = some (F.mapNodes L.visibleShapeNode,L.extra,M) := by
  classical
  intro r b j
  obtain ⟨F,hN,hEqSize,hT⟩ := labelled_plane_exact_size (L.bipartiteRetention M)
  have hSize : F.shape.size ≤ 3*b+c := by
    rw [hEqSize]
    exact (L.bipartite_size_le M).trans (Nat.add_le_add_left hMc _)
  let born : Fin m → Fin n := fun i => ⟨L.label i,hLabel i⟩
  let T := L.seed ∪ L.extra
  have hTcap : T.card ≤ r+j := Finset.card_union_le ..
  have hp : 0 < r+j := hRootPos
  let ref : Edge → Fin (r+j) := dictionaryTotalRef T hTcap hp
  let W := F.streams (L.shapeWord born ref)
  have hLengths := L.streams_lengths M born ref F hN hT
  have hRoots := branching_roots_le_leaves (L.asResourceForest.retain M) L.resourceParent
    (L.asResourceForest.retain_closed M)
  have hLM := Finset.card_le_card (L.asResourceForest.retained_leaves_marked M)
  change (leaves (L.asResourceForest.retain M) L.resourceParent).card ≤ M.card at hLM
  have hBornLen : W.newborn.length = b := hLengths.1
  have hRootLen : W.root.length ≤ c := by
    change (F.streams (L.shapeWord born ref)).root.length ≤ _
    rw [hLengths.2.1]
    omega
  have hRoleLen : W.role.length ≤ 3*b+c := hLengths.2.2.trans hSize
  let Z := L.initial ∪ (L.retainedBirths M).image L.label
  have hZcap : Z.card ≤ 2*r+b :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hInitial Finset.card_image_le)
  let ids := L.extra.equivFin
  let endPoint (p : Fin j × Bool) : ℕ :=
    if p.2 then (ids.symm p.1).val.2 else (ids.symm p.1).val.1
  have hEnd (p : Fin j × Bool) : endPoint p ∈ Z := by
    have hE := L.extra_endpoint_in_initial_or_retained offers (ids.symm p.1).property
      (v := endPoint p) (by cases h : p.2 <;> simp [endPoint,h])
    exact Finset.union_subset_union Finset.Subset.rfl
      (Finset.image_subset_image (L.retainedBirths_mono_marks hMSub)) hE
  let corner : Fin (2*j) → Fin (2*r+b) := fun s =>
    let q := (cornerEquiv j).symm s
    dictionaryRef Z hZcap ⟨endPoint q,hEnd q⟩
  have hExtraRead : cornersToEdges (fun ij => dictionaryRead Z 0 (corner (cornerEquiv j ij))) =
      L.extra := by
    have hRead : ∀ ij, dictionaryRead Z 0 (corner (cornerEquiv j ij)) = endPoint ij := by
      intro ij
      simp only [corner,Equiv.symm_apply_apply]
      exact dictionary_roundtrip Z hZcap 0 ⟨endPoint ij,hEnd ij⟩
    ext e
    simp only [cornersToEdges,Finset.mem_image,Finset.mem_univ,true_and,hRead]
    have hfresh (i : Fin j) : edge (endPoint (i,false)) (endPoint (i,true)) = (ids.symm i).val := by
      have hE := (ids.symm i).property
      have hh := L.hostCanonical _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hE).1).1
      simpa [endPoint] using edge_of_le hh.le
    constructor
    · rintro ⟨i,hi⟩
      exact ((hfresh i).symm.trans hi) ▸ (ids.symm i).property
    · intro he
      exact ⟨ids ⟨e,he⟩,by simp [hfresh]⟩
  let C := L.scaffold (L.retainedBirths M) L.extra
  have hCcap : C.card ≤ r+2*b+j := by
    have hh := L.scaffold_exact_card (L.retainedBirths M) (Finset.Subset.rfl (s := L.extra))
    change C.card = r+j+2*b at hh
    omega
  have hCpositive : 0 < r+2*b+j := by change 0 < r+j at hRootPos; omega
  let markRef := dictionaryTotalRef C hCcap hCpositive
  let markWord := M.toList.map markRef
  have hMarkLen : markWord.length ≤ c := by simpa [markWord] using hMc
  have hMarkRead : (markWord.map (dictionaryRead C (0,0))).toFinset = M := by
    rw [show markWord.map (dictionaryRead C (0,0)) = M.toList by
      rw [show markWord = M.toList.map markRef by rfl,List.map_map]
      have hLoad : M.toList.map (dictionaryRead C (0,0) ∘ markRef) = M.toList.map id :=
        List.map_congr_left fun e he =>
          dictionary_total_roundtrip C hCcap hCpositive (0,0) e
            (L.ordinary_marks_on_scaffold M hMOrd (Finset.mem_toList.mp he))
      simpa using hLoad]
    exact Finset.toList_toFinset M
  let code : ParameterizedShapeCode n r b j c :=
    ⟨shortPlaneCode ⟨F.shape,hSize⟩,exactListCode ⟨W.newborn,hBornLen⟩,
      boundedListCode ⟨W.role,hRoleLen⟩,boundedListCode ⟨W.root,hRootLen⟩,
      corner,boundedListCode ⟨markWord,hMarkLen⟩⟩
  have hLetters : (W.newborn.map Fin.val).toFinset = (L.retainedBirths M).image L.label := by
    have hEn := F.stream_newborn_map (L.shapeWord born ref) (L.shapeWord L.label ref)
      Fin.val (fun v => by
        cases v with
        | inl e => cases h : L.birthCode e <;> simp [BirthLog.shapeWord,h]
        | inr i => simp [BirthLog.shapeWord,born])
    change W.newborn.map Fin.val = (F.streams (L.shapeWord L.label ref)).newborn at hEn
    rw [hEn]
    exact L.birthKeys_eq M ref F hT
  have hD := L.decode_actual_plane born ref Fin.val (dictionaryRead T (0,0)) F ShapeStreams.empty
    (fun x p hx => ((hT x p).mp hx).2) (fun _ _ => rfl) (fun e he => by
      obtain ⟨h1,h2⟩ := (hT (.inl e) none).mp he
      have h1' : e ∈ L.asResourceForest.retain M := by
        simpa [BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding] using h1
      exact dictionary_total_roundtrip T hTcap hp (0,0) e
        (L.root_in_seed_or_extra M h1' ((L.bipartiteRoot_iff e).mp h2)))
  rw [ShapeStreams.cat_empty] at hD
  refine ⟨F,code,hT,?_⟩
  simp only [decodeParameterizedShape,code,readShortPlane_code,readExactList_code,readBoundedList_code,
    hLetters]
  rw [show (L.initial ∪ (L.retainedBirths M).image L.label) = Z by rfl,hExtraRead]
  change (shapeRead (physicalShapeStep Fin.val (dictionaryRead T (0,0))) F.shape none W >>= _) = _
  rw [hD]
  change some (F.mapNodes L.visibleShapeNode,L.extra,
    (markWord.map (dictionaryRead ((F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra)
      (0,0))).toFinset) = _
  rw [L.decodedScaffold_eq M F L.extra hT,hMarkRead]


end JSP960.BookJointSurvival
