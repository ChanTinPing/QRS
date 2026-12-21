module

public import BookJointSurvivalCappedClosed
@[expose] public section

/-! Each retained component is an actual decreasing walk of physical
triangle types before representative twins are removed. A global raw-walk
cutoff therefore bounds every captured chain and the prefix support size. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators List

theorem ResourceForest.full_component_chain {A : Type*} (T : ResourceForest A)
    (hS : ∀ x ∈ T.nodes, (children T.nodes T.parent x).card ≤ 1) (r : A) :
    (T.pathComponent T.nodes r).IsChain T.step := by
  let l := T.pathComponent T.nodes r
  have hL := T.pathComponent_pairwise T.nodes r
  have hN := T.pathComponent_nodup T.nodes r
  change l.IsChain T.step
  rw [List.isChain_iff_getElem]
  intro i hi

  let a := l.get ⟨i,by omega⟩
  let b := l.get ⟨i+1,by omega⟩
  change T.step a b
  have hA := (T.pathComponent_mem T.nodes r a).mp (List.get_mem l _)
  have hB := (T.pathComponent_mem T.nodes r b).mp (List.get_mem l _)
  have hne : a ≠ b := by
    intro h
    have hF := (List.nodup_iff_injective_get.mp hN) h
    exact (show i ≠ i+1 by omega) (congrArg Fin.val hF)
  have hle : T.depth a ≤ T.depth b := List.pairwise_iff_get.mp hL _ _ (by simp)
  have hPath : Relation.ReflTransGen T.step a b := by
    rcases T.routes_comparable_if_one_child hS hA.2 hB.2 with he | he
    · exact he
    · exact (not_le_of_gt (T.depth_strict_on_path he hne.symm) hle).elim
  rcases hPath.cases_head with he | ⟨z,hZ,hLast⟩
  · exact (hne he).elim
  · by_cases hz : z = b
    · exact hz ▸ hZ
    have hSmall := T.depth_strict z hZ.2.1 a hZ.2.2
    have hLarge := T.depth_strict_on_path hLast hz
    have hm := (T.pathComponent_mem T.nodes r z).mpr ⟨hZ.2.1,hA.2.tail hZ⟩
    change z ∈ l at hm
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hm
    have cmp (x y : ℕ) (hx : x < l.length) (hy : y < l.length) (hxy : x ≤ y) :
        T.depth (l.get ⟨x,hx⟩) ≤ T.depth (l.get ⟨y,hy⟩) := by
      rcases hxy.eq_or_lt with h | h
      · subst y
        exact le_rfl
      · exact List.pairwise_iff_get.mp hL _ _ h
    have hij : i < j := by
      by_contra hn
      have hC := cmp j i hj (by omega) (by omega)
      change T.depth l[j] ≤ T.depth a at hC
      rw [heq] at hC
      omega
    have hji : j < i+1 := by
      by_contra hn
      have hC := cmp (i+1) j (by omega) hj (by omega)
      change T.depth b ≤ T.depth l[j] at hC
      rw [heq] at hC
      omega
    omega

theorem BirthLog.raw_offer_link {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {e f : Edge} (h : (L.asResourceForest.chainForest M).step e f) :
    ∃ g ∈ faceEdges (L.resourceType ty e), g ∈ faceEdges (L.resourceType ty f) := by
  have hE := L.resourceType_owned_on_chain M ty hTy h.1
  have hF := L.resourceType_owned_on_chain M ty hTy h.2.1
  obtain ⟨i,a,hA,hTypeA⟩ := hE
  obtain ⟨j,b,hB,hTypeB⟩ := hF
  have hParent := ((L.asResourceForest.chainUp_iff M f e).mp h.2.2).1
  have hp : edge (L.parent j false) (L.parent j true) = e := by
    change L.resourceParent f = some e at hParent
    rw [hB] at hParent
    change L.resourceParent (edge (L.label j) (L.parent j b)) = some e at hParent
    rw [L.resourceParent_birth] at hParent
    exact Option.some.inj hParent
  refine ⟨e,?_,?_⟩
  · rw [L.birthFace_edges i hTypeA,hA]
    cases a <;> simp
  · rw [L.birthFace_edges j hTypeB,← hp]
    simp

def rawOfferWalkWithin {V : Type*} [LinearOrder V] (catalogue : Finset Offer)
    (prio : Offer → V) (d : ℕ) : Prop :=
  ∃ l : List Offer, l.length = d ∧ (∀ T ∈ l, T ∈ catalogue) ∧
    l.IsChain (fun A B => ∃ e ∈ faceEdges A, e ∈ faceEdges B) ∧
    l.Pairwise (fun A B => prio B < prio A)

set_option maxHeartbeats 900000 in
theorem BirthLog.chain_length_under_raw_offer_cap {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (catalogue : Finset Offer) (hT : ∀ i, ty i ∈ catalogue) (prio : Offer → ℝ)
    (hClock : ∀ e f, (L.asResourceForest.chainForest M).step e f →
      prio (L.resourceType ty f) < prio (L.resourceType ty e))
    (d : ℕ) (hCap : ¬ rawOfferWalkWithin catalogue prio d) (r : L.chainRootType M) :
    (L.clockChains M ty r.val).length < d := by
  classical
  let T := L.asResourceForest.chainForest M
  let ls := T.pathComponent T.nodes r.val
  let U := (L.retainedBirths M).image (L.clockRepresentative M)
  have hSub : (T.pathComponent U r.val).toFinset ⊆ ls.toFinset := by
    intro e he
    rw [List.mem_toFinset,T.pathComponent_mem] at he ⊢
    obtain ⟨⟨i,hi,rfl⟩,hRoute⟩ := And.imp_left Finset.mem_image.mp he
    exact ⟨L.rep_in_chain M hi,hRoute⟩
  have hN₁ := T.pathComponent_nodup U r.val
  have hN₂ := T.pathComponent_nodup T.nodes r.val
  have hLe := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hN₁,List.toFinset_card_of_nodup hN₂] at hLe
  have hRealLen : (L.clockChains M ty r.val).length ≤ ls.length := by
    simpa [BirthLog.clockChains,U,ls,T] using hLe
  by_contra! hLarge
  let ts := ls.map (L.resourceType ty)
  have hTSize : ts.length = ls.length := List.length_map _
  have hChain := T.full_component_chain (fun _ h => L.asResourceForest.chain_degree_at_most_one M h) r.val
  have hLink : ts.IsChain (fun A B => ∃ e ∈ faceEdges A, e ∈ faceEdges B) := by
    exact List.isChain_map_of_isChain (L.resourceType ty)
      (fun _ _ h => L.raw_offer_link M ty hTy h) hChain
  have hOrd : ts.Pairwise (fun A B => prio B < prio A) := by
    have h := T.pathComponent_clock_order (fun _ h => L.asResourceForest.chain_degree_at_most_one M h)
      T.nodes r.val (prio ∘ L.resourceType ty) hClock
    change (ls.map (L.resourceType ty)).Pairwise _
    rw [List.pairwise_map] at h ⊢
    exact h
  apply hCap
  refine ⟨ts.take d,by simp [hTSize,min_eq_left (hLarge.trans hRealLen)],?_ ,
    hLink.take d,hOrd.take⟩
  intro A hA
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hA)
  have hIn := (T.pathComponent_mem T.nodes r.val e).mp he
  have hType := L.resourceType_owned_on_chain M ty hTy hIn.1
  obtain ⟨i,b,rfl,hFace⟩ := hType
  rw [L.resourceType_born]
  exact hT i

end JSP960.BookJointSurvival
