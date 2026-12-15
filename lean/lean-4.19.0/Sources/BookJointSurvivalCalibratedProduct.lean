import BookJointSurvivalShapeNumbering

/-! Local pair factors are charged at distinct child coordinates. Seed
factors and pair factors occupy disjoint tested slots; omitted local
probabilities are at most one, and uncharged core priorities are paid by
the explicit lower floor on the scalar weight. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

theorem finite_calibrated_slot_product {J R P C : Type*}
    [Fintype J] [Fintype R] [Fintype P] [Fintype C]
    (rootSlot : R ↪ J) (pairSlot : P ↪ J) (paid : P ↪ C)
    (hDis : Disjoint (Set.range rootSlot) (Set.range pairSlot))
    (factor : J → ℝ) (w : C → ℝ) {q floor : ℝ}
    (hFact : ∀ j, 0 ≤ factor j ∧ factor j ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hf : 0 < floor) (hf1 : floor ≤ 1) (hw : ∀ a, floor ≤ w a)
    (hRoot : ∀ r, factor (rootSlot r) ≤ q)
    (hPair : ∀ p, factor (pairSlot p) ≤ w (paid p))
    (need loss : ℕ) (hNeed : need ≤ Fintype.card R)
    (hLoss : Fintype.card C - Fintype.card P ≤ loss) :
    (∏ j, factor j) ≤ q^need * floor⁻¹^loss * ∏ a, w a := by
  classical
  let A := Finset.univ.map rootSlot
  let B := Finset.univ.map pairSlot
  let T := Finset.univ.map paid
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hv
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hu
    exact Set.disjoint_left.mp hDis ⟨a,ha⟩ ⟨b,hb⟩
  have hRem : (∏ j ∈ Finset.univ \ (A∪B), factor j) ≤ 1 := by
    calc
      _ ≤ ∏ _j ∈ (Finset.univ : Finset J) \ (A∪B), (1 : ℝ) :=
        Finset.prod_le_prod (fun j _ => (hFact j).1) (fun j _ => (hFact j).2)
      _ = 1 := by simp
  have hMain : (∏ j, factor j) ≤ (∏ a ∈ A, factor a)*(∏ b ∈ B, factor b) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (A∪B)),Finset.prod_union hAB]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hRem
      (mul_nonneg (Finset.prod_nonneg (fun a _ => (hFact a).1))
        (Finset.prod_nonneg (fun b _ => (hFact b).1)))
  have hA : (∏ a ∈ A, factor a) ≤ q^need := by
    rw [show A = Finset.univ.map rootSlot by rfl,Finset.prod_map]
    calc
      _ ≤ ∏ _ : R, q := Finset.prod_le_prod (fun r _ => (hFact _).1) (fun r _ => hRoot r)
      _ = q^(Fintype.card R) := by simp
      _ ≤ _ := pow_le_pow_of_le_one hq hq1 hNeed
  have hB : (∏ b ∈ B,factor b) ≤ ∏ a ∈ T,w a := by
    dsimp [B,T]
    rw [Finset.prod_map,Finset.prod_map]
    exact Finset.prod_le_prod (fun p _ => (hFact (pairSlot p)).1) (fun p _ => hPair p)
  have hPay : (∏ a ∈ T,w a) ≤ floor⁻¹^loss * ∏ a,w a := by
    apply paid_subset_full_weight Finset.univ T (Finset.subset_univ T) w hf hf1
      (fun a _ => hw a) loss
    simpa [T] using hLoss
  calc
    _ ≤ _ := hMain
    _ ≤ q^need * (floor⁻¹^loss * ∏ a,w a) :=
      mul_le_mul hA (hB.trans hPay) (Finset.prod_nonneg (fun j _ => (hFact j).1)) (by positivity)
    _ = _ := by ring

noncomputable def BirthLog.decodedRootSlot {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) :
    {e // e ∈ L.seed \ L.asResourceForest.retain M} ↪
      {q // q ∈ (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M} := by
  classical
  refine ⟨fun e => ⟨.inl e.val,?_⟩,?_⟩
  · simpa [LabelledPlane.shapeRequests,L.visibleResources_eq M F hT] using
      (Finset.mem_sdiff.mp e.property)
  · intro a b hh
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val hh))

noncomputable def BirthLog.decodedPairSlot {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) :
    {j // j ∈ L.eligiblePairedBirths M} ↪
      {q // q ∈ (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M} := by
  classical
  let address (j : {j // j ∈ L.eligiblePairedBirths M}) : ShapeAssayRequest :=
    let i := (L.choosePaidTarget M j).child
    .inr ((L.label j.val,L.pivot j.val),(L.label i,L.pivot i))
  refine ⟨fun j => ⟨address j,?_⟩,?_⟩
  · let W := L.choosePaidTarget M j
    have hj := (Finset.mem_filter.mp j.property).2.1
    have hPair := (L.decoded_pair_cut_iff M F hT hOrient W.child j.val).mpr
      ⟨hj,W.childSide,W.rootSide,W.link⟩
    simp [address,W,LabelledPlane.shapeRequests,hPair,hPair.1,hPair.2.1]
  · intro j k hh
    apply Subtype.ext
    have he := Sum.inr.inj (congrArg Subtype.val hh)
    exact L.labelInj (congrArg (fun p : (ℕ × Edge) × (ℕ × Edge) => p.1.1) he)

theorem BirthLog.decoded_slots_disjoint {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) :
    Disjoint (Set.range (L.decodedRootSlot M F hT)) (Set.range (L.decodedPairSlot M F hT hOrient)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨e,rfl⟩ ⟨j,hj⟩
  have h := congrArg Subtype.val hj
  cases h

end JSP960.BookJointSurvival
