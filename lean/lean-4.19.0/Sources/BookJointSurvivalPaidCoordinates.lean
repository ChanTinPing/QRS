module

public import BookJointSurvivalTimeChamber
@[expose] public section

/-! One charge per selected child *clock*, not one charge per incoming
logical path. Unpaid coordinates cost only the counted cut/twin budget. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

structure BirthLog.PaidTarget {m : ℕ} (L : BirthLog m) (marks : Finset Edge) (j : Fin m) where
  child : Fin m
  childSide : Bool
  rootSide : Bool
  link : (L.asResourceForest.chainForest marks).step
    (L.bornEdge j rootSide) (L.bornEdge child childSide)

noncomputable def BirthLog.choosePaidTarget {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (j : {i // i ∈ L.eligiblePairedBirths M}) : L.PaidTarget M j.val := by
  classical
  have hh : j.val ∉ L.retainedTwins M ∧ ∃ (i : Fin m) (b d : Bool),
      (L.asResourceForest.chainForest M).step (L.bornEdge j.val d) (L.bornEdge i b) := by
    have hj := j.property
    simp only [BirthLog.eligiblePairedBirths,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    exact hj
  exact Classical.choice (by
    obtain ⟨i,b,d,h⟩ := hh.2
    exact ⟨⟨i,b,d,h⟩⟩)

theorem BirthLog.PaidTarget.child_retained {m : ℕ} {L : BirthLog m} {M : Finset Edge}
    {j : Fin m} (h : L.PaidTarget M j) : h.child ∈ L.retainedBirths M := by
  classical
  have hr := ((L.asResourceForest.mem_chainNodes_iff M _).mp h.link.2.1).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.childSide,hr⟩

theorem BirthLog.paid_child_separates_parents {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    {j k : Fin m} (h : L.PaidTarget M j) (h' : L.PaidTarget M k)
    (he : h.child = h'.child) : j = k := by
  have hPar := ((L.asResourceForest.chainUp_iff M _ _).mp h.link.2.2).1
  have hPar' := ((L.asResourceForest.chainUp_iff M _ _).mp h'.link.2.2).1
  have hSame := (L.sameBirth_parent ⟨h.child,h.childSide,h'.childSide,rfl,
    congrArg (fun i => L.bornEdge i h'.childSide) he.symm⟩ :
    L.resourceParent (L.bornEdge h.child h.childSide) =
      L.resourceParent (L.bornEdge h'.child h'.childSide))
  have hEq : L.bornEdge j h.rootSide = L.bornEdge k h'.rootSide :=
    Option.some.inj (hPar.symm.trans (hSame.trans hPar'))
  have hSlots : (j,h.rootSide) = (k,h'.rootSide) := L.birth_code_injective hEq
  exact congrArg Prod.fst hSlots

theorem BirthLog.exists_paid_coordinate {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (j : {i // i ∈ L.eligiblePairedBirths M}) :
    ∃ a : L.clockCoord M ty, L.physicalCoordinate M ty a = ty (L.choosePaidTarget M j).child := by
  classical
  change ty (L.choosePaidTarget M j).child ∈ Set.range (L.physicalCoordinate M ty)
  rw [L.physicalCoordinate_range]
  exact Finset.mem_image.mpr ⟨_,(L.choosePaidTarget M j).child_retained,rfl⟩

noncomputable def BirthLog.paidCoordinate {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (j : {i // i ∈ L.eligiblePairedBirths M}) : L.clockCoord M ty :=
  Classical.choose (L.exists_paid_coordinate M ty j)

theorem BirthLog.paidCoordinate_spec {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (j : {i // i ∈ L.eligiblePairedBirths M}) :
    L.physicalCoordinate M ty (L.paidCoordinate M ty j) = ty (L.choosePaidTarget M j).child :=
  Classical.choose_spec (L.exists_paid_coordinate M ty j)

theorem BirthLog.paidCoordinate_injective {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i) :
    Function.Injective (L.paidCoordinate M ty) := by
  intro j k h
  apply Subtype.ext
  apply L.paid_child_separates_parents M (L.choosePaidTarget M j) (L.choosePaidTarget M k)
  apply L.birthType_injective ty hTy
  rw [← L.paidCoordinate_spec M ty j,← L.paidCoordinate_spec M ty k,h]

/-- To extend the product on genuinely paid slots to all retained
coordinates, price only the number of missing slots, uniformly over
the values of their read priorities. -/
theorem paid_subset_full_weight {ι : Type*} [DecidableEq ι]
    (all paid : Finset ι) (hSub : paid ⊆ all) (w : ι → ℝ)
    {q : ℝ} (hQ : 0 < q) (hQ1 : q ≤ 1)
    (hMin : ∀ i ∈ all, q ≤ w i) (loss : ℕ) (hLoss : all.card - paid.card ≤ loss) :
    (∏ i ∈ paid,w i) ≤ q⁻¹^loss * ∏ i ∈ all,w i := by
  have hNonneg : 0 ≤ ∏ i ∈ paid,w i :=
    Finset.prod_nonneg (fun i hi => hQ.le.trans (hMin i (hSub hi)))
  have hMiss : q^((all \ paid).card) ≤ ∏ i ∈ all \ paid,w i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hQ.le)
      (fun i hi => hMin i (Finset.mem_sdiff.mp hi).1)
  have hC : (all \ paid).card ≤ loss := by
    rw [Finset.card_sdiff_of_subset hSub]
    exact hLoss
  have hPow := pow_le_pow_of_le_one hQ.le hQ1 hC
  have hProd : q^loss * (∏ i ∈ paid,w i) ≤ ∏ i ∈ all,w i := by
    rw [← Finset.prod_sdiff hSub]
    exact mul_le_mul_of_nonneg_right (hPow.trans hMiss) hNonneg
  rw [inv_pow]
  exact (le_inv_mul_iff₀ (pow_pos hQ _)).mpr hProd

end JSP960.BookJointSurvival
