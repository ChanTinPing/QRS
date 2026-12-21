module

public import BookPrivateCavitySameMStaticObservedBlockFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rowBoolState (r : Bool → V → Bool) : RowState V :=
  (Finset.univ.filter (fun x=>r false x),Finset.univ.filter (fun x=>r true x))

omit [DecidableEq V] in
theorem rowBoolState_exclusive (r : Bool → V → Bool) (x : V) :
    rowExclusive (rowBoolState r) x ↔ r false x≠r true x := by
  cases h1 : r false x <;> cases h2 : r true x <;> simp [rowBoolState,rowExclusive,h1,h2]

noncomputable def literalRowComponent (A : V → V → Bool) (r : Bool → V → Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) : V → V :=
  rowXorComp A (rowBoolState r) hs hl

omit [DecidableEq V] in
theorem literalRowComponent_iff (A : V → V → Bool) (r : Bool → V → Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (x y : V) :
    literalRowComponent A r hs hl x=literalRowComponent A r hs hl y ↔
      Relation.ReflTransGen (exclusiveEdge A (r false) (r true)) x y := by
  unfold literalRowComponent rowXorComp
  rw [neighborComponent_iff,SimpleGraph.reachable_iff_reflTransGen]
  have he : (neighborSimpleGraph (rowXorNeighbors A (rowBoolState r))
      (rowXorNeighbors_symm A (rowBoolState r) hs) (rowXorNeighbors_loopless A (rowBoolState r) hl)).Adj =
      exclusiveEdge A (r false) (r true) := by
    funext x y
    apply propext
    change y∈rowXorNeighbors A (rowBoolState r) x ↔ _
    rw [mem_rowXorNeighbors,rowBoolState_exclusive,rowBoolState_exclusive]
    unfold exclusiveEdge
    tauto
  rw [he]

noncomputable def literalComponentImage (R : Finset V) (C : V → V) := R.image C

noncomputable def literalComponentOf (R : Finset V) (C : V → V) (hR : R.Nonempty) (x : V) :
    {v // v∈literalComponentImage R C} := by
  classical
  exact if h : x∈R then ⟨C x,Finset.mem_image_of_mem C h⟩ else
    ⟨C (Classical.choose hR),Finset.mem_image_of_mem C (Classical.choose_spec hR)⟩

omit [Fintype V] in
theorem literalComponentOf_eq (R : Finset V) (C : V → V) (hR : R.Nonempty) (x : V) (h : x∈R) :
    (literalComponentOf R C hR x).1=C x := by simp [literalComponentOf,h]

noncomputable def literalComponentRep (R : Finset V) (C : V → V)
    (v : {z // z∈literalComponentImage R C}) : V :=
  Classical.choose (Finset.mem_image.mp v.2)

omit [Fintype V] in
theorem literalComponentRep_spec (R : Finset V) (C : V → V)
    (v : {z // z∈literalComponentImage R C}) :
    literalComponentRep R C v∈R ∧ C (literalComponentRep R C v)=v.1 :=
  Classical.choose_spec (Finset.mem_image.mp v.2)

omit [Fintype V] in
theorem literalComponentOf_size (R : Finset V) (C : V → V) (hR : R.Nonempty)
    (j : {z // z∈literalComponentImage R C}) :
    restrictedComponentSize R (literalComponentOf R C hR) j=restrictedComponentSize R C j.1 := by
  unfold restrictedComponentSize
  have he : R.filter (fun x=>literalComponentOf R C hR x=j)=R.filter (fun x=>C x=j.1) := by
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hx=>?_
    rw [Subtype.ext_iff,literalComponentOf_eq R C hR x hx]
  rw [he]
theorem literalComponentOf_square_mass (R : Finset V) (C : V → V) (hR : R.Nonempty) :
    restrictedComponentSquareMass R (literalComponentOf R C hR) = restrictedComponentSquareMass R C := by
  classical
  let e : {z // z∈literalComponentImage R C} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  unfold restrictedComponentSquareMass
  simp_rw [literalComponentOf_size]
  have hMap : (Finset.univ : Finset {z // z∈literalComponentImage R C}).map e=literalComponentImage R C := by
    ext x
    refine ⟨?_,?_⟩
    · intro hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
      exact j.2
    · intro hx
      exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
  have hSubs := Finset.sum_subset (f:=fun j=>restrictedComponentSize R C j^2)
    (Finset.subset_univ (literalComponentImage R C)) (by
      intro j _ hj
      have hE : R.filter (fun x=>C x=j)=∅ := by
        ext x
        simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
        exact fun ⟨hx,h⟩=>hj (Finset.mem_image.mpr ⟨x,hx,h⟩)
      simp [restrictedComponentSize,hE])
  calc
    _ = ∑ x∈(Finset.univ : Finset {z // z∈literalComponentImage R C}).map e,
        restrictedComponentSize R C x^2 := (Finset.sum_map ..).symm
    _ = _ := by rw [hMap,hSubs]

omit [DecidableEq V] in
theorem allowedRows_same_xor_support (A : V → V → Bool) (r₀ q : Bool → V → Bool) (p : ℕ)
    (h : colourPairAllowed A r₀ q p) : xorRowsSupport q=xorRowsSupport r₀ := by
  ext x
  have hx := h.1 x
  simp only [xorRowsSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  cases a : q false x <;> cases b : q true x <;>
    cases c : r₀ false x <;> cases d : r₀ true x <;> simp [a,b,c,d] at hx ⊢

theorem literalComponent_projected_payoff (R : Finset V) (C : V → V) (hR : R.Nonempty)
    (W : V×V → ℝ) (q : Bool → V → Bool) (hQ : xorRowsSupport q⊆R) :
    rowCrossPayoff (literalComponentOf R C hR) W q=rowCrossPayoff C W q := by
  classical
  unfold rowCrossPayoff crossTerms
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro xy _
  have hz (x : V) (hx : x∉R) : rowSign q x=0 := by
    have hxx : q false x=q true x := by
      by_contra hh
      exact hx (hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    simp [rowSign,hxx]
  by_cases h1 : xy.1∈R
  · by_cases h2 : xy.2∈R
    · simp only [show (literalComponentOf R C hR xy.1≠literalComponentOf R C hR xy.2) ↔ C xy.1≠C xy.2 by
        rw [ne_eq,ne_eq,Subtype.ext_iff,literalComponentOf_eq R C hR xy.1 h1,
          literalComponentOf_eq R C hR xy.2 h2]]
    · simp [hz _ h2]
  · simp [hz _ h1]

theorem pairColourE_congr_allowed (A : V → V → Bool) (r₀ : Bool → V → Bool)
    (p : ℕ) (f g : (Bool → V → Bool) → ℝ)
    (hs : ∀ q,colourPairAllowed A r₀ q p → f q=g q) :
    pairColourE A r₀ p f=pairColourE A r₀ p g := by
  classical
  unfold pairColourE
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : colourPairAllowed A r₀ q p
  · rw [hs _ hq]
  · simp [pairColourIndicator,hq]

theorem literal_rowCross_arbitrary_parity (A : V → V → Bool) (r₀ : Bool → V → Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (W : V×V → ℝ) (B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hW : ∀ xy,xy.1∈xorRowsSupport r₀ → xy.2∈xorRowsSupport r₀ → |W xy|≤B)
    (hSize : ∀ j,restrictedComponentSize (xorRowsSupport r₀) (literalRowComponent A r₀ hs hl) j≤M) :
    |pairColourE A r₀ p (rowCrossPayoff (literalRowComponent A r₀ hs hl) W)|≤2*B*M^2 ∧
      pairColourE A r₀ p (fun q=>(rowCrossPayoff (literalRowComponent A r₀ hs hl) W q)^2)≤
        8*B^2*(restrictedComponentSquareMass (xorRowsSupport r₀) (literalRowComponent A r₀ hs hl))^2 := by
  classical
  let R := xorRowsSupport r₀
  let C := literalRowComponent A r₀ hs hl
  by_cases hR : R.Nonempty
  · let c := literalComponentOf R C hR
    let rep := literalComponentRep R C
    have hRep (j : {z // z∈literalComponentImage R C}) :
        c (rep j)=j ∧ r₀ false (rep j)≠r₀ true (rep j) := by
      have hh := literalComponentRep_spec R C j
      refine ⟨Subtype.ext ((literalComponentOf_eq R C hR _ hh.1).trans hh.2),?_⟩
      exact (Finset.mem_filter.mp hh.1).2
    have hPath (x : V) (hx : r₀ false x≠r₀ true x) : Relation.ReflTransGen
        (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (c x)) := by
      apply (literalRowComponent_iff A r₀ hs hl x (rep (c x))).mp
      have hx' : x∈R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      exact (literalComponentOf_eq R C hR x hx').symm.trans (literalComponentRep_spec R C (c x)).2.symm
    have hComp (x y : V) (he : A x y=true) (hx : r₀ false x≠r₀ true x) (hy : r₀ false y≠r₀ true y) :
        c x=c y := by
      apply Subtype.ext
      rw [literalComponentOf_eq R C hR x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩),
        literalComponentOf_eq R C hR y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)]
      exact (literalRowComponent_iff A r₀ hs hl x y).mpr (.single ⟨he,hx,hy⟩)
    have hSize' (j : {z // z∈literalComponentImage R C}) : restrictedComponentSize R c j≤M := by
      rw [literalComponentOf_size]
      exact hSize _
    have h := actual_rowCross_arbitrary_parity A r₀ p h₀ c rep hRep hPath hComp W B M hB hM hW hSize'
    have hEq (q : Bool → V → Bool) (hq : colourPairAllowed A r₀ q p) :
        rowCrossPayoff c W q=rowCrossPayoff C W q := by
      apply literalComponent_projected_payoff
      rw [allowedRows_same_xor_support A r₀ q p hq]
    have h₁ := pairColourE_congr_allowed A r₀ p _ _ hEq
    have h₂ := pairColourE_congr_allowed A r₀ p (fun q=>(rowCrossPayoff c W q)^2)
      (fun q=>(rowCrossPayoff C W q)^2) (fun q hq=>congrArg (fun x : ℝ=>x^2) (hEq q hq))
    rw [h₁,h₂,literalComponentOf_square_mass] at h
    exact h
  · have hEq (q : Bool → V → Bool) (hq : colourPairAllowed A r₀ q p) : rowCrossPayoff C W q=0 := by
      have hSign (x : V) : rowSign q x=0 := by
        have hRowEq : q false x=q true x := by
          by_cases he : q false x=q true x
          · exact he
          exfalso
          have hmem : x∈xorRowsSupport q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
          rw [allowedRows_same_xor_support A r₀ q p hq] at hmem
          exact hR ⟨x,hmem⟩
        simp [rowSign,hRowEq]
      simp [rowCrossPayoff,hSign]
    change |pairColourE A r₀ p (rowCrossPayoff C W)|≤2*B*M^2 ∧
      pairColourE A r₀ p (fun q=>(rowCrossPayoff C W q)^2)≤8*B^2*(restrictedComponentSquareMass R C)^2
    rw [pairColourE_congr_allowed A r₀ p _ (fun _=>0) hEq,
      pairColourE_congr_allowed A r₀ p (fun q=>(rowCrossPayoff C W q)^2) (fun _=>0)
        (fun q hq=>by change (rowCrossPayoff C W q)^2=0; rw [hEq q hq]; norm_num)]
    constructor
    · simp only [pairColourE,mul_zero,Finset.sum_const_zero,zero_div,abs_zero]; positivity
    · simp only [pairColourE,mul_zero,Finset.sum_const_zero,zero_div]; positivity

theorem literal_jointColour_cross_any_parity {I : Type*} [Fintype I] [DecidableEq I]
    (A : V → V → Bool) (r₀ : I → Bool → V → Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h₀ : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (W : I → V×V → ℝ) (B M χ : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hW : ∀ i xy,xy.1∈xorRowsSupport (r₀ i) → xy.2∈xorRowsSupport (r₀ i) → |W i xy|≤B)
    (hSize : ∀ i j,restrictedComponentSize (xorRowsSupport (r₀ i)) (literalRowComponent A (r₀ i) hs hl) j≤M)
    (hC : ∀ i,restrictedComponentSquareMass (xorRowsSupport (r₀ i)) (literalRowComponent A (r₀ i) hs hl)≤χ)
    (hN : 0<(Fintype.card I:ℝ)) :
    jointColourE A r₀ p
       (fun r=>((∑ i,rowCrossPayoff (literalRowComponent A (r₀ i) hs hl) (W i) (r i))/(Fintype.card I:ℝ))^2) ≤
      (8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2 := by
  have h (i : I) := literal_rowCross_arbitrary_parity A (r₀ i) p (h₀ i) hs hl (W i) B M hB hM (hW i) (hSize i)
  apply jointColour_nonzero_mean_second_le A r₀ p hA h₀ _ _ _ (by positivity) hN (fun i=>(h i).1)
  intro i
  refine (h i).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by unfold restrictedComponentSquareMass; positivity) (hC i) _

end JSP960.BookPrivateCavity.SameM
