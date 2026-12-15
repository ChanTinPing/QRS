import BookPrivateCavityPhysicalLinkDrift

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

def sharePhysicalOffer (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (e f : CutEdge g) : Prop :=
  e ≠ f ∧ ∃ a : CutFace os, e ∈ physicalFace g os hw a ∧ f ∈ physicalFace g os hw a

def linkRelation (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (x : GraphVertex g) (e f : CutEdge g) : Prop :=
  endpointOf e.1 x.1 ∧ endpointOf f.1 x.1 ∧ sharePhysicalOffer g os hw e f

noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (x : GraphVertex g) (e f : CutEdge g) :
    Decidable (linkRelation g os hw x e f) := Classical.propDecidable _

noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (e f : CutEdge g) :
    Decidable (sharePhysicalOffer g os hw e f) := Classical.propDecidable _

theorem physicalTransition_entry (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (e f : CutEdge g) :
    (resourceOpEuclidean (physicalTransition g os hw D)) (EuclideanSpace.single f 1) e =
      if sharePhysicalOffer g os hw e f then D⁻¹ else 0 := by
  classical
  rw [physicalTransition_by_triangles,map_smul,map_sum]
  let z := resourceEuclidean.symm (EuclideanSpace.single f 1)
  change D⁻¹ * ((∑ a : CutFace os, triangleBlock g os hw a) z) e = _
  simp only [ContinuousLinearMap.sum_apply,Finset.sum_apply,triangleBlock_coeff]
  have h (a : CutFace os) :
      (∑ i : CutEdge g, if e ∈ physicalFace g os hw a ∧ i ∈ physicalFace g os hw a ∧ i ≠ e
        then z i else 0) =
      (if e ∈ physicalFace g os hw a ∧ f ∈ physicalFace g os hw a ∧ f ≠ e then (1:ℝ) else 0) := by
    rw [Finset.sum_eq_single f]
    · simp [z,EuclideanSpace.single_apply]
    · intro j _ hj
      simp [z,EuclideanSpace.single_apply,hj,Ne.symm hj]
    · simp
  simp_rw [h]
  by_cases hE : sharePhysicalOffer g os hw e f
  · obtain ⟨hne,a,ha,hf⟩ := hE
    rw [Finset.sum_eq_single a,if_pos ⟨ha,hf,Ne.symm hne⟩,if_pos ⟨hne,a,ha,hf⟩,mul_one]
    · intro b _ hba
      apply if_neg
      rintro ⟨hb,hb',_⟩
      apply hba
      apply Subtype.ext
      exact offer_eq_of_two_edges (fun h => hne (Subtype.ext h))
        ((mem_physicalFace g os hw b e).mp hb) ((mem_physicalFace g os hw b f).mp hb')
        ((mem_physicalFace g os hw a e).mp ha) ((mem_physicalFace g os hw a f).mp hf)
    · simp
  · rw [if_neg hE]
    have hz (a : CutFace os) : ¬ (e ∈ physicalFace g os hw a ∧ f ∈ physicalFace g os hw a ∧ f ≠ e) :=
      fun h => hE ⟨Ne.symm h.2.2,a,h.1,h.2.1⟩
    simp [hz]

theorem physicalLink_entry (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g) (e f : CutEdge g) :
    (localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x)
      (EuclideanSpace.single f 1) e = if linkRelation g os hw x e f then D⁻¹ else 0 := by
  classical
  let l := graphLeft g
  let r := graphRight g
  let b (i : CutEdge g) := starMark l r x i
  have hmask : starMask l r x (EuclideanSpace.single f 1) = b f • EuclideanSpace.single f 1 := by
    ext j
    simp only [starMask_coord,b, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    split
    · subst j; simp
    · simp
  simp only [localLinkOp, ContinuousLinearMap.comp_apply]
  change starMask l r x ((resourceOpEuclidean (physicalTransition g os hw D))
    (starMask l r x (EuclideanSpace.single f 1))) e = _
  rw [hmask,map_smul,starMask_coord,PiLp.smul_apply,smul_eq_mul,physicalTransition_entry]
  change b e * (b f * (if sharePhysicalOffer g os hw e f then D⁻¹ else 0)) = _
  simp only [b,l,r,graphStarMark,linkRelation]
  by_cases he : endpointOf e.1 x.1 <;> by_cases hf : endpointOf f.1 x.1 <;>
    by_cases h : sharePhysicalOffer g os hw e f <;> simp [he,hf,h]


section Walk
variable {R : Type*} [Fintype R] [DecidableEq R] (adj : R → R → Prop)
  [DecidableRel adj]

def closedWalkCone : ℕ → R → R → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k+1, i, j => ∑ v, if adj i v then closedWalkCone k v j else 0

def closedWalkCount (k : ℕ) : ℕ := ∑ i, closedWalkCone adj k i i

theorem eucPow_walk (A : EucOp R) (q : ℝ)
    (hA : ∀ i j, A (EuclideanSpace.single j 1) i = if adj i j then q else 0)
    (k : ℕ) (i j : R) :
    ((A^k) (EuclideanSpace.single j 1)) i = q^k * (closedWalkCone adj k i j : ℝ) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,ContinuousLinearMap.one_apply,EuclideanSpace.single_apply,
      closedWalkCone,one_mul]
    split <;> simp_all
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply,eucOperator_expand]
    simp only [hA,ih,closedWalkCone,pow_succ',Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split <;> ring

theorem eucTrace_walk (A : EucOp R) (q : ℝ)
    (hA : ∀ i j, A (EuclideanSpace.single j 1) i = if adj i j then q else 0) (k : ℕ) :
    cavityTrace (A^k) = q^k * (closedWalkCount adj k : ℝ) := by
  simp only [cavityTrace,closedWalkCount,eucPow_walk adj A q hA,Nat.cast_sum,Finset.mul_sum]

end Walk

theorem physicalLink_trace_walk (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g) (k : ℕ) :
    physicalLocalTrace g os hw D x k = (D⁻¹)^k * (closedWalkCount (linkRelation g os hw x) k : ℝ) := by
  exact eucTrace_walk (linkRelation g os hw x) _ _ (physicalLink_entry g os hw D x) k


open MeasureTheory JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Replay
open scoped ENNReal
variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_book_with_link_walk_counts
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (edgeWitness : CutEdge g) (tags : List Root)
    (e : Root → CutEdge g) (m : ℕ) (hn : 2*m = 0 ∨ 2*m - 1 ≤ L)
    {D r δ B β : ℝ} (k j : ℕ) (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hno : ∀ e : CutEdge g, e.1.1 ≠ e.1.2)
    (hWalk : ∀ x : GraphVertex g,
      (D⁻¹)^(2^(j+1)) * (closedWalkCount (linkRelation g os.toFinset hw x) (2^(j+1)) : ℝ) ≤
      (max 0 (1-δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i)))^2 + β^(2^(j+1)))
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : spectralBudget (CutEdge g) (normalizedFinalTime D) B (2*(δ+β)) k * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)

    (hm : 2 * (2 * (B * D))^2 ≤ (m : ℝ) + 1)
    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      (1/2 : ℝ)^m ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) (2*m)
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  apply canonical_private_book_with_local_links hw edgeWitness tags e m hn k hD hr0 hr hδ hB
    (add_nonneg hδ hβ) hno _ hCount hForce hmin hSmall hm hε hε1
  intro x
  apply physical_link_discrepancy_of_trace g os.toFinset hw hD hδ hβ hno hForce x j
  rw [physicalLink_trace_walk]
  exact hWalk x

end JSP960.BookPrivateCavity

