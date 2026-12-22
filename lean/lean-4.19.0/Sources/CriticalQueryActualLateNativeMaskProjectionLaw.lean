module

public import CriticalQueryActualLateNativeLayerMaskLaw
public import CriticalQueryActualLateNativeMaskedConditioning
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1800000 in
theorem native_masked_reference_projection_exact (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let P := bitField (E:=Finset V) q hq h1
    let A := bitField (E:=↥M) q hq h1
    let B := bitField (E:={e : Finset V // e∉M}) q hq h1
    pushMass (fun x (i : ↥M)=>x i.val) (tiltedMass P (vetoWeight (erTriangleFree R)))=
      tiltedMass A (completion B (nativeMaskedOkBool R M)) := by
  classical
  dsimp only
  let P := bitField (E:=Finset V) q hq h1
  let A := bitField (E:=↥M) q hq h1
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1
  let splitM := split (fun x=>x∈M)
  let ok := nativeMaskedOkBool R M
  let μ := oneReplica A B ok
  let C := erTriangleFree R
  funext v
  have hμ : μ=eventProb P C := native_one_replica_masked_reference R M q hq h1
  have hm (x : Finset V→Bool) : P.mass x=A.mass (splitM x).1*B.mass (splitM x).2 := by
    have hm' := split_mass (fun x=>x∈M) q hq h1 x
    have hI :
        @Finset.univ _ (Subtype.fintype (fun y : Finset V=>y∈M))=
          @Finset.univ _ (Finset.Subtype.fintype M) := by ext; simp
    dsimp only [bitField,split] at hm'
    rw [hI] at hm'
    exact hm'
  have ht (x : Finset V→Bool) : C x ↔ ok (splitM x).1 (splitM x).2=true := by
    have he : nativeMaskedFill M (splitM x).1 (splitM x).2=x := splitM.left_inv x
    unfold ok C
    rw [native_masked_ok_bool_iff,he]
  have hs := Fintype.sum_equiv splitM
    (fun x=>if (splitM x).1=v then P.mass x*vetoWeight C x else 0)
    (fun w=>if w.1=v then
      if ok w.1 w.2 then A.mass w.1*B.mass w.2 else 0
    else 0) (by
      intro x
      by_cases hv : (splitM x).1=v
      · simp only [hv,ite_true,hm]
        unfold vetoWeight
        by_cases htf : C x
        · have hb := (ht x).mp htf
          rw [hv] at hb
          simp only [htf,hb,ite_true,mul_one]
        · have hNot : ¬ok (splitM x).1 (splitM x).2=true := fun h=>htf ((ht x).mpr h)
          rw [hv] at hNot
          simp only [htf,hNot,ite_false,mul_zero,Bool.false_eq_true]
      · simp only [hv,ite_false])
  rw [Fintype.sum_prod_type] at hs
  have hsum : (∑ x,if (splitM x).1=v then P.mass x*vetoWeight C x else 0)=A.mass v*completion B ok v := by
    rw [hs,sum_eq_single v]
    · unfold completion
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hy : ok v y=true <;> simp [hy]
    · intro w _ hw
      simp [hw]
    · simp
  change pushMass (fun x=> (splitM x).1) (tiltedMass P (vetoWeight C)) v=
    A.mass v*completion B ok v/μ
  unfold pushMass tiltedMass
  rw [mean_vetoWeight,←hμ,←hsum,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hx : (splitM x).1=v <;> simp [hx]

#print axioms native_masked_reference_projection_exact
end
end JSP960.CriticalQuery.Reference
