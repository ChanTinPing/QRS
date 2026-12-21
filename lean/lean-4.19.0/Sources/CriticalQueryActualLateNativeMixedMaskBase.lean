module

public import CriticalQueryActualLateNativeMaskedProjectionRelative
@[expose] public section

/-! Pure-visible and pure-hidden triangle vetoes form an exact product
base. Only mixed triangles may convey hidden information to reads. -/
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def nativeHiddenMaskTriangleRoster (R : Finset V) (M : Finset (Finset V)) :=
  (triangleRoster R).filter (fun t=>Disjoint (triangleMask t) M)

omit [Fintype V] in
def nativeMixedMaskTriangleRoster (R : Finset V) (M : Finset (Finset V)) :=
  (triangleRoster R).filter (fun t=>¬Disjoint (triangleMask t) M ∧ ¬triangleMask t⊆M)

omit [Fintype V] in
def nativeHiddenMaskGood (R : Finset V) (M : Finset (Finset V)) (h : HiddenMaskBits M) : Prop :=
  avoids (fun t=>allPresent (triangleMask t)) (nativeHiddenMaskTriangleRoster R M)
    (nativeMaskedFill M (fun _=>false) h)

omit [Fintype V] in
theorem native_hidden_constraints_independent_of_visible (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    nativeHiddenMaskGood R M h ↔
      avoids (fun t=>allPresent (triangleMask t)) (nativeHiddenMaskTriangleRoster R M)
        (nativeMaskedFill M v h) := by
  constructor
  · intro h0 t ht h1
    apply h0 t ht
    intro e he
    have hx := h1 e he
    have hM : e∉M := fun hm=>disjoint_left.mp (mem_filter.mp ht).2 he hm
    simpa only [nativeMaskedFill,dif_neg hM] using hx
  · intro h1 t ht h0
    apply h1 t ht
    intro e he
    have hx := h0 e he
    have hM : e∉M := fun hm=>disjoint_left.mp (mem_filter.mp ht).2 he hm
    simpa only [nativeMaskedFill,dif_neg hM] using hx

omit [Fintype V] in
def nativePureMaskTriangleRoster (R : Finset V) (M : Finset (Finset V)) :=
  nativeHiddenMaskTriangleRoster R M∪maskedVisibleTriangleRoster (triangleRoster R) M

omit [Fintype V] in
def nativeLayerPureMaskTriangleRoster (R : Finset V) (M : Finset (Finset V)) :=
  ((univ : Finset Bool)×ˢ nativeHiddenMaskTriangleRoster R M)∪
    (({false} : Finset Bool)×ˢ maskedVisibleTriangleRoster (triangleRoster R) M)

omit [Fintype V] in
def nativeLayerMixedMaskTriangleRoster (R : Finset V) (M : Finset (Finset V)) :=
  (univ : Finset Bool)×ˢ nativeMixedMaskTriangleRoster R M

omit [Fintype V] in
theorem native_mask_triangle_roster_partition (R : Finset V) (M : Finset (Finset V)) :
    let B := nativePureMaskTriangleRoster R M
    let S := nativeMixedMaskTriangleRoster R M
    Disjoint B S ∧ B∪S=triangleRoster R := by
  dsimp only
  classical
  have hm (t : Finset V) : t∈nativePureMaskTriangleRoster R M↔
      t∈triangleRoster R ∧ (Disjoint (triangleMask t) M ∨ triangleMask t⊆M) := by
    simp only [nativePureMaskTriangleRoster,nativeHiddenMaskTriangleRoster,maskedVisibleTriangleRoster,mem_union,mem_filter]
    tauto
  constructor
  · apply disjoint_left.mpr
    intro t hp hm'
    rw [hm] at hp
    have h := (mem_filter.mp hm').2
    tauto
  · ext t
    simp only [mem_union,hm,nativeMixedMaskTriangleRoster,mem_filter]
    tauto

omit [Fintype V] in
theorem native_layer_mask_triangle_roster_partition (R : Finset V) (M : Finset (Finset V)) :
    let B := nativeLayerPureMaskTriangleRoster R M
    let S := nativeLayerMixedMaskTriangleRoster R M
    Disjoint B S ∧ B∪S=maskedTwoTriangleRoster R M := by
  dsimp only
  classical
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    have hh := (mem_filter.mp (mem_product.mp hj).2).2
    rcases mem_union.mp hi with hi|hi
    · exact hh.1 ((mem_filter.mp (mem_product.mp hi).2).2)
    · exact hh.2 ((mem_filter.mp (mem_product.mp hi).2).2)
  · ext i
    obtain ⟨b,t⟩:=i
    have hPure : t∈triangleRoster R→Disjoint (triangleMask t) M→¬triangleMask t⊆M := by
      intro ht hd hs
      have hC := triangleMask_card ht
      obtain ⟨e,he⟩ := card_pos.mp (show 0<(triangleMask t).card by omega)
      exact disjoint_left.mp hd he (hs he)
    simp only [nativeLayerPureMaskTriangleRoster,nativeLayerMixedMaskTriangleRoster,nativeHiddenMaskTriangleRoster,
      nativeMixedMaskTriangleRoster,maskedVisibleTriangleRoster,maskedTwoTriangleRoster,mem_union,
      mem_product,mem_filter,mem_univ,true_and,Prod.fst,Prod.snd,mem_singleton]
    by_cases ht : t∈triangleRoster R
    · have H := hPure ht
      tauto
    · tauto

omit [Fintype V] in
theorem native_one_mask_pure_avoidance_iff (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    avoids (fun i=>allPresent (triangleMask i)) (nativePureMaskTriangleRoster R M)
      (nativeMaskedFill M v h) ↔ nativeVisibleMaskGood R M v∧nativeHiddenMaskGood R M h := by
  rw [native_visible_constraints_independent_of_hidden R M v h,
    native_hidden_constraints_independent_of_visible R M v h]
  constructor
  · exact fun h=>⟨fun t ht=>h t (mem_union_right _ ht),fun t ht=>h t (mem_union_left _ ht)⟩
  · rintro ⟨hV,hH⟩ t ht
    rcases mem_union.mp ht with ht|ht
    · exact hH t ht
    · exact hV t ht

omit [Fintype V] in
theorem native_two_mask_pure_avoidance_iff (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : Bool→HiddenMaskBits M) :
    avoids (fun i=>allPresent (maskedLayerTriangle M i)) (nativeLayerPureMaskTriangleRoster R M)
      (nativeMaskedTwoArray M v h) ↔
      (nativeVisibleMaskGood R M v∧nativeHiddenMaskGood R M (h false)∧nativeHiddenMaskGood R M (h true)) := by
  constructor
  · intro hv
    refine ⟨?_,?_⟩
    · apply (native_visible_constraints_independent_of_hidden R M v (h false)).mpr
      intro t ht hT
      apply hv (false,t) (mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr rfl,ht⟩))
      exact (native_masked_layer_triangle_eval M v h false t).mpr hT
    · have hh (b : Bool) : nativeHiddenMaskGood R M (h b) := by
        apply (native_hidden_constraints_independent_of_visible R M v (h b)).mpr
        intro t ht hT
        apply hv (b,t) (mem_union_left _ (mem_product.mpr ⟨mem_univ _,ht⟩))
        exact (native_masked_layer_triangle_eval M v h b t).mpr hT
      exact ⟨hh false,hh true⟩
  · rintro ⟨hV,h₀,h₁⟩ ⟨b,t⟩ ht hT
    have hh := (native_masked_layer_triangle_eval M v h b t).mp hT
    rcases mem_union.mp ht with ht|ht
    · have ht' := (mem_product.mp ht).2
      cases b
      · exact (native_hidden_constraints_independent_of_visible R M v (h false)).mp h₀ t ht' hh
      · exact (native_hidden_constraints_independent_of_visible R M v (h true)).mp h₁ t ht' hh
    · have hb := mem_singleton.mp (mem_product.mp ht).1
      change b=false at hb
      subst b
      exact (native_visible_constraints_independent_of_hidden R M v (h false)).mp hV t (mem_product.mp ht).2 hh

set_option maxHeartbeats 1200000 in
theorem native_one_mask_pure_normalizer_product (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=Finset V) q hq h1)
      (avoids (fun i=>allPresent (triangleMask i)) (nativePureMaskTriangleRoster R M))=
      eventProb (bitField (E:=↥M) q hq h1) (nativeVisibleMaskGood R M)*
        eventProb (bitField (E:={e : Finset V // e∉M}) q hq h1) (nativeHiddenMaskGood R M) := by
  classical
  let e := split (fun x=>x∈M)
  have hEq : avoids (fun i=>allPresent (triangleMask i)) (nativePureMaskTriangleRoster R M)=
      (fun x=>nativeVisibleMaskGood R M (e x).1∧nativeHiddenMaskGood R M (e x).2) := by
    funext x
    have hf : nativeMaskedFill M (e x).1 (e x).2=x := e.left_inv x
    have h := native_one_mask_pure_avoidance_iff R M (e x).1 (e x).2
    rw [hf] at h
    exact propext h
  rw [hEq]
  exact eventProb_bit_split M q hq h1 _ _

set_option maxHeartbeats 1800000 in
theorem native_two_mask_pure_normalizer_product (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=MaskedLayers M) q hq h1)
      (avoids (fun i=>allPresent (maskedLayerTriangle M i)) (nativeLayerPureMaskTriangleRoster R M))=
      eventProb (bitField (E:=↥M) q hq h1) (nativeVisibleMaskGood R M)*
        (eventProb (bitField (E:={e : Finset V // e∉M}) q hq h1) (nativeHiddenMaskGood R M))^2 := by
  classical
  let P := bitField (E:=MaskedLayers M) q hq h1
  let A := bitField (E:=↥M) q hq h1
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1
  let e := nativeReadLayerEquiv M
  let Veto := nativeVisibleMaskGood R M
  let HVeto := nativeHiddenMaskGood R M
  let pred := avoids (fun i=>allPresent (maskedLayerTriangle M i)) (nativeLayerPureMaskTriangleRoster R M)
  let f (z : VisibleMaskBits M×(HiddenMaskBits M×HiddenMaskBits M)) :=
    (if Veto z.1 then A.mass z.1 else 0)*
      ((if HVeto z.2.1 then B.mass z.2.1 else 0)*(if HVeto z.2.2 then B.mass z.2.2 else 0))
  have hs (x : MaskedLayers M→Bool) : (if pred x then P.mass x else 0)=f (e x) := by
    have hP : P.mass x=A.mass (e x).1*(B.mass (e x).2.1*B.mass (e x).2.2) :=
      native_masked_layer_product_mass M q hq h1 x
    have hh := native_two_mask_pure_avoidance_iff R M (e x).1 (fun b=>if b then (e x).2.2 else (e x).2.1)
    change pred (e.symm (e x))↔_ at hh
    rw [e.symm_apply_apply] at hh
    simp only [Bool.false_eq_true,if_false,if_true] at hh
    unfold f
    by_cases hV : Veto (e x).1 <;> by_cases h0 : HVeto (e x).2.1 <;> by_cases h1' : HVeto (e x).2.2
    all_goals have hEquiv : pred x↔(Veto (e x).1∧HVeto (e x).2.1∧HVeto (e x).2.2) := hh
    all_goals simp [hEquiv,hV,h0,h1',hP]
  have hsum := Fintype.sum_equiv e (fun x=>if pred x then P.mass x else 0) f hs
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_prod_type] at hsum
  change (∑ x,if pred x then P.mass x else 0)=eventProb A Veto*(eventProb B HVeto)^2
  rw [hsum]
  unfold f eventProb
  simp only [←mul_sum,pow_two]
  rw [←sum_mul]
  let g := fun i=>if HVeto i then B.mass i else 0
  change (∑ i,if Veto i then A.mass i else 0)*(∑ i,g i*(∑ j,g j))=
    (∑ i,if Veto i then A.mass i else 0)*((∑ i,g i)*(∑ j,g j))
  exact congrArg (fun u=>(∑ i,if Veto i then A.mass i else 0)*u) (sum_mul _ _ _).symm

#print axioms native_mask_triangle_roster_partition
#print axioms native_two_mask_pure_normalizer_product
end
end JSP960.CriticalQuery.Reference
