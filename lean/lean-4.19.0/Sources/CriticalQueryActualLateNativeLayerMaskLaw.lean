module

public import CriticalQueryActualLateNativeLayerMaskGeometry
public import CriticalQueryReferenceERTriangleVeto
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev HiddenMaskBits (M : Finset (Finset V)) := {e : Finset V // e∉M}→Bool
abbrev VisibleMaskBits (M : Finset (Finset V)) := ↥M→Bool

omit [Fintype V] in
def nativeMaskedFill (M : Finset (Finset V)) (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    Finset V→Bool :=
  fun e=>if p : e∈M then v ⟨e,p⟩ else h ⟨e,p⟩

omit [Fintype V] in
def nativeMaskedTwoArray (M : Finset (Finset V)) (v : VisibleMaskBits M) (h : Bool→HiddenMaskBits M) :
    MaskedLayers M→Bool
  | .inl e=>v e
  | .inr (i,e)=>h i e

omit [Fintype V] in
theorem native_masked_two_array_eval (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : Bool→HiddenMaskBits M) (i : Bool) (e : Finset V) :
    nativeMaskedTwoArray M v h (maskedLayerEdge M i e)=nativeMaskedFill M v (h i) e := by
  unfold maskedLayerEdge nativeMaskedFill
  split <;> rfl

omit [Fintype V] in
theorem native_masked_layer_triangle_eval (M : Finset (Finset V)) (v : VisibleMaskBits M)
    (h : Bool→HiddenMaskBits M) (i : Bool) (t : Finset V) :
    allPresent (maskedLayerTriangle M (i,t)) (nativeMaskedTwoArray M v h) ↔
      allPresent (triangleMask t) (nativeMaskedFill M v (h i)) := by
  constructor
  · intro H e he
    rw [←native_masked_two_array_eval M v h i e]
    exact H _ (mem_image_of_mem _ he)
  · intro H e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (native_masked_two_array_eval M v h i z).trans (H z hz)

omit [Fintype V] in
theorem native_masked_two_avoidance_eq (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : Bool→HiddenMaskBits M) :
    avoids (fun t=>allPresent (maskedLayerTriangle M t)) (maskedTwoTriangleRoster R M)
      (nativeMaskedTwoArray M v h) ↔
      (erTriangleFree R (nativeMaskedFill M v (h false))∧erTriangleFree R (nativeMaskedFill M v (h true))) := by
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro t ht ha
      have hi : (false,t)∈maskedTwoTriangleRoster R M := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,ht⟩,Or.inl rfl⟩
      exact H _ hi ((native_masked_layer_triangle_eval M v h false t).mpr ha)
    · intro t ht ha
      by_cases hv : triangleMask t⊆M
      · have hi : (false,t)∈maskedTwoTriangleRoster R M := mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _,ht⟩,Or.inl rfl⟩
        apply H _ hi
        apply (native_masked_layer_triangle_eval M v h false t).mpr
        intro e he
        have h' := ha e he
        simpa only [nativeMaskedFill,dite_eq_left (hv he)] using h'
      · have hi : (true,t)∈maskedTwoTriangleRoster R M := mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _,ht⟩,Or.inr hv⟩
        exact H _ hi ((native_masked_layer_triangle_eval M v h true t).mpr ha)
  · intro H i hi hI
    obtain ⟨b,t⟩ := i
    have ht := (mem_product.mp (mem_filter.mp hi).1).2
    have htf := (native_masked_layer_triangle_eval M v h b t).mp hI
    cases b
    · exact H.1 t ht htf
    · exact H.2 t ht htf

omit [Fintype V] in
def nativeReadLayerEquiv (M : Finset (Finset V)) :
    (MaskedLayers M→Bool)≃(VisibleMaskBits M×(HiddenMaskBits M×HiddenMaskBits M)) where
  toFun w := (fun e=>w (.inl e), fun e=>w (.inr (false,e)), fun e=>w (.inr (true,e)))
  invFun vh := nativeMaskedTwoArray M vh.1 (fun b=>if b then vh.2.2 else vh.2.1)
  left_inv w := by
    funext e
    cases e with
    | inl x => rfl
    | inr ie => obtain ⟨i,x⟩ := ie; cases i <;> rfl
  right_inv w := by ext <;> rfl

theorem native_masked_layer_product_mass (M : Finset (Finset V)) (q : ℝ) (hq : 0≤q) (h1 : q≤1)
    (w : MaskedLayers M→Bool) :
    let z := nativeReadLayerEquiv M w
    (bitField q hq h1).mass w=(bitField q hq h1).mass z.1*
      ((bitField q hq h1).mass z.2.1*(bitField q hq h1).mass z.2.2) := by
  dsimp only [bitField]
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool]
  change (∏ y,bernWeight q (w (.inl y)))*((∏ y,bernWeight q (w (.inr (true,y))))*
    (∏ y,bernWeight q (w (.inr (false,y)))))=_
  rw [mul_comm (∏ y,bernWeight q (w (.inr (true,y)))) (∏ y,bernWeight q (w (.inr (false,y))))]
  rfl

def nativeMaskedOkBool (R : Finset V) (M : Finset (Finset V)) (v : VisibleMaskBits M) (h : HiddenMaskBits M) : Bool := by
  classical
  exact decide (erTriangleFree R (nativeMaskedFill M v h))

omit [Fintype V] in
theorem native_masked_ok_bool_iff (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    nativeMaskedOkBool R M v h=true ↔ erTriangleFree R (nativeMaskedFill M v h) := by
  simp [nativeMaskedOkBool]

set_option maxHeartbeats 1200000 in
theorem native_one_replica_masked_reference
    (R : Finset V) (M : Finset (Finset V)) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    oneReplica (bitField q hq h1) (bitField q hq h1) (nativeMaskedOkBool R M)=
      eventProb (bitField (E:=Finset V) q hq h1) (erTriangleFree R) := by
  classical
  let P := bitField (E:=Finset V) q hq h1
  let A := bitField (E:=↥M) q hq h1
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1
  let e := split (fun x=>x∈M)
  have hsum := Fintype.sum_equiv e
    (fun x=>if erTriangleFree R x then P.mass x else 0)
    (fun z=>if nativeMaskedOkBool R M z.1 z.2 then A.mass z.1*B.mass z.2 else 0)
    (by
      intro x
      have he : nativeMaskedFill M (e x).1 (e x).2=x := e.left_inv x
      have hm : P.mass x=A.mass (e x).1*B.mass (e x).2 := by
        have hm' := split_mass (fun x=>x∈M) q hq h1 x
        have hI :
            @Finset.univ _ (Subtype.fintype (fun y : Finset V=>y∈M))=
              @Finset.univ _ (Finset.Subtype.fintype M) := by ext; simp
        dsimp only [bitField,split] at hm'
        rw [hI] at hm'
        exact hm'
      have hb : nativeMaskedOkBool R M (e x).1 (e x).2=true ↔ erTriangleFree R x := by
        rw [native_masked_ok_bool_iff,he]
      change (if erTriangleFree R x then P.mass x else 0)=
        (if nativeMaskedOkBool R M (e x).1 (e x).2 then A.mass (e x).1*B.mass (e x).2 else 0)
      by_cases ht : erTriangleFree R x
      · rw [ite_eq_left ht,ite_eq_left (hb.mpr ht),hm]
      · rw [ite_eq_right ht,ite_eq_right (fun h=>ht (hb.mp h))])
  rw [oneReplica_eq_joint]
  rw [Fintype.sum_prod_type] at hsum
  exact hsum.symm

set_option maxHeartbeats 1500000 in
theorem native_two_replicas_masked_reference
    (R : Finset V) (M : Finset (Finset V)) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    twoReplicas (bitField q hq h1) (bitField q hq h1) (nativeMaskedOkBool R M)=
      eventProb (bitField (E:=MaskedLayers M) q hq h1)
        (avoids (fun t=>allPresent (maskedLayerTriangle M t)) (maskedTwoTriangleRoster R M)) := by
  classical
  let P := bitField (E:=MaskedLayers M) q hq h1
  let A := bitField (E:=↥M) q hq h1
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1
  let e := nativeReadLayerEquiv M
  let pred := avoids (fun t=>allPresent (maskedLayerTriangle M t)) (maskedTwoTriangleRoster R M)
  let f (z : VisibleMaskBits M×(HiddenMaskBits M×HiddenMaskBits M)) :=
    if nativeMaskedOkBool R M z.1 z.2.1 && nativeMaskedOkBool R M z.1 z.2.2
    then A.mass z.1*(B.mass z.2.1*B.mass z.2.2) else 0
  have hs (x : MaskedLayers M→Bool) :
      (if pred x then P.mass x else 0)=f (e x) := by
    have hP : P.mass x=A.mass (e x).1*(B.mass (e x).2.1*B.mass (e x).2.2) :=
      native_masked_layer_product_mass M q hq h1 x
    unfold f
    rw [←hP]
    have hE := native_masked_two_avoidance_eq R M (e x).1
      (fun b=>if b then (e x).2.2 else (e x).2.1)
    change pred (e.symm (e x))↔_ at hE
    rw [e.symm_apply_apply] at hE
    simp only [Bool.false_eq_true,ite_false,ite_true] at hE
    have hh : ((nativeMaskedOkBool R M (e x).1 (e x).2.1 &&
        nativeMaskedOkBool R M (e x).1 (e x).2.2)=true) ↔ pred x := by
      rw [Bool.and_eq_true,native_masked_ok_bool_iff,native_masked_ok_bool_iff]
      exact hE.symm
    by_cases hu : pred x
    · rw [ite_eq_left hu,ite_eq_left (hh.mpr hu)]
    · rw [ite_eq_right hu,ite_eq_right (fun hv=>hu (hh.mp hv))]
  have hsum := Fintype.sum_equiv e (fun x=>if pred x then P.mass x else 0) f hs
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_prod_type] at hsum
  unfold twoReplicas
  change (∑ v,A.mass v*(∑ y,∑ z,if nativeMaskedOkBool R M v y && nativeMaskedOkBool R M v z then
    B.mass y*B.mass z else 0))=(∑ x,if pred x then P.mass x else 0)
  rw [hsum]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  unfold f
  split <;> simp

#print axioms native_one_replica_masked_reference
#print axioms native_two_replicas_masked_reference
end
end JSP960.CriticalQuery.Reference
