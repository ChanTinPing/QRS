module

public import BookPrivateCavitySameMStaticObservedCommonColor
public import BookPrivateCavitySameMStaticMultiRootCrossBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]

theorem arbitrary_parity_color_cross_mean (O C : Finset J) (hC : C≠∅) :
    (∑ s∈parityColorings O true,colorChar C s)=
      if C=O then ((parityColorings O true).card:ℝ) else 0 := by
  classical
  by_cases h : C=O
  · subst C
    simp only [if_true]
    rw [show (∑ s∈parityColorings O true,colorChar O s)=
        ∑ _s∈parityColorings O true,(1:ℝ) from
      Finset.sum_congr rfl fun s hs=>by simpa [parityColorings,boolSign] using (Finset.mem_filter.mp hs).2]
    simp
  · simp only [if_neg h]
    unfold parityColorings
    rw [Finset.sum_filter]
    have hin (s : J→Bool) : (if colorChar O s=boolSign true then colorChar C s else 0) =
        (1/2)*(colorChar C s)+(1/2)*(colorChar O s*colorChar C s) := by
      have hh := congrArg (fun x : ℝ=>x*colorChar C s) (parityIndicator_eq O s true)
      simp only [apply_ite,one_mul,zero_mul] at hh
      have he : ((if colorChar O s=boolSign true then 1 else 0):ℝ)*colorChar C s =
          (if colorChar O s=boolSign true then colorChar C s else 0) := by split <;> simp
      rw [←he,hh]
      simp [boolSign]; ring
    simp_rw [hin,Finset.sum_add_distrib,←Finset.mul_sum,colorChar_sum_cross O C,if_neg (Ne.symm h),
      mul_zero,add_zero]
    have ht := colorChar_sum_cross C ∅
    simpa [colorChar,hC] using congrArg (fun s : ℝ=>(1/2)*s) ht

theorem arbitrary_parity_score_mean (O : Finset J)
    (C : Finset (Finset J)) (w : Finset J→ℝ) (hC : ∅∉C) :
    (∑ s∈parityColorings O true,colorScore C w s) =
      ((parityColorings O true).card:ℝ)*(if O∈C then w O else 0) := by
  classical
  unfold colorScore
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  by_cases h : O∈C
  · rw [if_pos h,Finset.sum_eq_single O]
    · rw [arbitrary_parity_color_cross_mean O O (fun h' => hC (h' ▸ h)),if_pos rfl,mul_comm]
    · intro j hj hne
      rw [arbitrary_parity_color_cross_mean O j (fun h' => hC (h' ▸ hj)),if_neg hne,mul_zero]
    · exact fun h'=>False.elim (h' h)
  · rw [if_neg h,mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j≠O := fun h'=>h (h' ▸ hj)
    rw [arbitrary_parity_color_cross_mean O j (fun h' => hC (h' ▸ hj)),if_neg hne,mul_zero]

theorem arbitrary_parity_score_second (O : Finset J) (C : Finset (Finset J)) (w : Finset J→ℝ) :
    ((∑ s∈parityColorings O true,(colorScore C w s)^2)/((parityColorings O true).card:ℝ))≤
      2*(∑ S∈C,(w S)^2) := by
  classical
  have hN : 0<(Fintype.card (J→Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hAll := colorScore_sum_sq C w
  by_cases ho : O=∅
  · subst O
    have he : parityColorings (∅ : Finset J) true=Finset.univ := by ext; simp [parityColorings,colorChar,boolSign]
    rw [he,Finset.card_univ,hAll,mul_div_cancel_left₀ _ hN.ne']
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun j _=>sq_nonneg _) (by norm_num)
  · rw [parityColorings_card_real O true (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ho))]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>sq_nonneg _)).trans_eq ?_
    rw [hAll]
    ring

theorem actual_rowCross_arbitrary_parity (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) (comp : V→J) (rep : J→V)
    (hrep : ∀ i,comp (rep i)=i ∧ r₀ false (rep i)≠r₀ true (rep i))
    (hpath : ∀ x,r₀ false x≠r₀ true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → r₀ false x≠r₀ true x → r₀ false y≠r₀ true y → comp x=comp y)
    (W : V×V→ℝ) (B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hW : ∀ xy,xy.1∈xorRowsSupport r₀ → xy.2∈xorRowsSupport r₀ → |W xy|≤B)
    (hSize : ∀ j,restrictedComponentSize (xorRowsSupport r₀) comp j≤M) :
    |pairColourE A r₀ p (rowCrossPayoff comp W)|≤2*B*M^2 ∧
      pairColourE A r₀ p (fun q=>(rowCrossPayoff comp W q)^2)≤
        8*B^2*(restrictedComponentSquareMass (xorRowsSupport r₀) comp)^2 := by
  classical
  let O := oddComponents (exclusiveRootCount comp (r₀ false) (r₀ true))
    (exclusiveRootCount comp (r₀ true) (r₀ false))
  let H := fun s : J→Bool=>colorChar O s=boolSign true
  let C := crossRoster comp
  let w := fun S=>crossCoeff comp (fun xy=>W xy*rowSign r₀ xy.1*rowSign r₀ xy.2) S
  let e := pairColourOrientationEquiv A r₀ p h₀ comp rep hrep hpath hcomp
  have hSum (g : (J→Bool)→ℝ) :
      (∑ s : {s // H s},g s.1)=∑ s∈parityColorings O true,g s := by
    unfold parityColorings H
    rw [←Finset.sum_subtype_eq_sum_filter]
    simp
  have hZ : (Fintype.card {s // H s}:ℝ)=((parityColorings O true).card:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using hSum (fun _=>1)
  have hPos : 0<((parityColorings O true).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(fun _=>true),by simp [parityColorings,colorChar,boolSign]⟩
  have hf (s : {s // H s}) : rowCrossPayoff comp W (e s).1=colorScore C w s.1 := by
    rw [pairColourOrientationEquiv_value A r₀ p h₀ comp rep hrep hpath hcomp]
    exact rowCrossPayoff_after_orientation comp W r₀ _
  have hW' (xy : V×V) : |W xy*rowSign r₀ xy.1*rowSign r₀ xy.2|≤B := by
    rw [abs_mul,abs_mul,rowSign_abs,rowSign_abs]
    by_cases hx : r₀ false xy.1=r₀ true xy.1 <;> by_cases hy : r₀ false xy.2=r₀ true xy.2
    · simp [hx,hy,hB]
    · simp [hx,hy,hB]
    · simp [hx,hy,hB]
    · simp only [hx,hy,if_false,mul_one]
      exact hW xy (by simp [xorRowsSupport,hx]) (by simp [xorRowsSupport,hy])
  have hSupp (xy : V×V) (h : ¬(xy.1∈xorRowsSupport r₀ ∧ xy.2∈xorRowsSupport r₀)) :
      W xy*rowSign r₀ xy.1*rowSign r₀ xy.2=0 := by
    have he : ¬(r₀ false xy.1≠r₀ true xy.1 ∧ r₀ false xy.2≠r₀ true xy.2) := by
      simpa [xorRowsSupport] using h
    push_neg at he
    by_cases h₁ : r₀ false xy.1=r₀ true xy.1
    · simp [rowSign,h₁]
    · simp [rowSign,he h₁]
  constructor
  · rw [pairColourE_as_uniform_orientation A r₀ p H e (rowCrossPayoff comp W)]
    change |(∑ s : {s // H s},rowCrossPayoff comp W (e s).1)/(Fintype.card {s // H s}:ℝ)| ≤ _
    simp_rw [hf]
    rw [hSum,hZ,arbitrary_parity_score_mean,mul_div_cancel_left₀ _ hPos.ne']
    · split
      · rename_i h
        obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp h
        rw [←he]
        have hh := crossCoeff_le_restricted_sizes (xorRowsSupport r₀) comp _ B hB hW' hSupp (comp xy.1) (comp xy.2)
        refine hh.trans ?_
        rw [pow_two,mul_assoc (2*B)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hSize _) (hSize _) (by unfold restrictedComponentSize; positivity) hM
      · rw [abs_zero]
        positivity
    · intro h
      have h := crossRoster_card_two comp ∅ h
      simp at h
  · rw [pairColourE_as_uniform_orientation A r₀ p H e (fun q=>(rowCrossPayoff comp W q)^2)]
    change (∑ s : {s // H s},(rowCrossPayoff comp W (e s).1)^2)/(Fintype.card {s // H s}:ℝ)≤_
    simp_rw [hf]
    rw [hSum (fun s=>(colorScore C w s)^2),hZ]
    refine (arbitrary_parity_score_second O C w).trans ?_
    have hVar := crossCoeff_sq_sum_restricted_le (xorRowsSupport r₀) comp _ B hB hW' hSupp
    linarith only [mul_le_mul_of_nonneg_left hVar (by norm_num : (0:ℝ)≤2)]

theorem jointColour_nonzero_mean_second_le (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : Reservoir.triangleFreeBool A) (h0 : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (f : I→(Bool→V→Bool)→ℝ) (C B : ℝ) (hC : 0≤C) (hN : 0<(Fintype.card I:ℝ))
    (hMean : ∀ i,|pairColourE A (r₀ i) p (f i)| ≤ C)
    (hB : ∀ i,pairColourE A (r₀ i) p (fun x=>(f i x)^2)≤B) :
    jointColourE A r₀ p (fun r=>((∑ i,f i (r i))/(Fintype.card I:ℝ))^2)≤B/Fintype.card I+C^2 := by
  classical
  let n := (Fintype.card I:ℝ)
  let mass := fun r : I→Bool→V→Bool=>jointColourIndicator A r₀ r p/
    (∑ q : I→Bool→V→Bool,jointColourIndicator A r₀ q p)
  have hm (g : (I→Bool→V→Bool)→ℝ) :
      jointColourE A r₀ p g=finiteWeightedMean mass g := by
    unfold jointColourE finiteWeightedMean mass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun r _=>by ring)
  have hScale : jointColourE A r₀ p (fun r=>((∑ i,f i (r i))/n)^2)=
      jointColourE A r₀ p (fun r=>(∑ i,f i (r i))^2)/n^2 := by
    unfold jointColourE
    simp_rw [div_pow,←mul_div_assoc]
    rw [←Finset.sum_div]
    ring
  rw [hScale,hm,finiteWeightedMean_count_sq mass Finset.univ (fun i r=>f i (r i))]
  simp_rw [←hm]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
  calc
    _ ≤ ∑ i : I,∑ j : I,((if i=j then B else 0)+C^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i=j
      · subst j
        simp only [if_true,←pow_two]
        rw [jointColour_one_moment A r₀ p hA h0 i (fun q=>(f i q)^2)]
        exact (hB i).trans (le_add_of_nonneg_right (sq_nonneg _))
      · simp only [if_neg hij,zero_add]
        rw [jointColour_two_moments A r₀ p hA h0 i j hij]
        refine (le_abs_self _).trans ?_
        rw [abs_mul,pow_two]
        exact mul_le_mul (hMean i) (hMean j) (abs_nonneg _) hC
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        Finset.sum_const,nsmul_eq_mul,Finset.card_univ,n]
      field_simp [hN.ne']
      ring

theorem actual_multiRoot_cross_any_parity
    {J : I→Type*} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
    (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : Reservoir.triangleFreeBool A) (h₀ : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (comp : ∀ i,V→J i) (rep : ∀ i,J i→V)
    (hrep : ∀ i j,comp i (rep i j)=j ∧ r₀ i false (rep i j)≠r₀ i true (rep i j))
    (hpath : ∀ i x,r₀ i false x≠r₀ i true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ i false) (r₀ i true)) x (rep i (comp i x)))
    (hcomp : ∀ i x y,A x y=true → r₀ i false x≠r₀ i true x → r₀ i false y≠r₀ i true y → comp i x=comp i y)
    (W : I→V×V→ℝ)
    (B M χ : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hW : ∀ i xy,xy.1∈xorRowsSupport (r₀ i) → xy.2∈xorRowsSupport (r₀ i) → |W i xy|≤B)
    (hSize : ∀ i j,restrictedComponentSize (xorRowsSupport (r₀ i)) (comp i) j≤M)
    (hC : ∀ i,restrictedComponentSquareMass (xorRowsSupport (r₀ i)) (comp i)≤χ)
    (hN : 0<(Fintype.card I:ℝ)) :
    jointColourE A r₀ p
       (fun r=>((∑ i,rowCrossPayoff (comp i) (W i) (r i))/(Fintype.card I:ℝ))^2) ≤
      (8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2 := by
  have h (i : I) := actual_rowCross_arbitrary_parity A (r₀ i) p (h₀ i) (comp i) (rep i)
    (hrep i) (hpath i) (hcomp i) (W i) B M hB hM (hW i) (hSize i)
  apply jointColour_nonzero_mean_second_le A r₀ p hA h₀ _ _ _ (by positivity) hN (fun i=>(h i).1)
  intro i
  refine (h i).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by unfold restrictedComponentSquareMass; positivity) (hC i) _

end JSP960.BookPrivateCavity.SameM
