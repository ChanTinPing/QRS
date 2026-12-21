module

public import CriticalQueryReferenceActionResidualTF
public import CriticalQueryReferenceVetoTraceTilt
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

/-- Marginalize the exact conditional TF probability over observed
augmented tape fibers. This keeps the supplemental exact bits rather
than projecting them out before invoking the remainder law. -/
theorem reference_action_residual_tilt_projected
    (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (i : ℕ)
    (f : ((ℕ×List (Finset V×Bool))×(Finset V→Option Bool))→β) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let τ := referenceActionAugmentedTape R g i
    let D := fun x => (referenceActionState R g x i).found
    let A := vetoWeight (fun x => erTriangleFree (R\D x) x)
    let w := fun x => eventProb p (erTriangleFree (R\D x))
    pushMass (f∘τ) (tiltedMass p A)=pushMass (f∘τ) (tiltedMass p w) := by
  classical
  dsimp only
  let p := bitField (E:=Finset V) q hp.le hq.le
  let τ := referenceActionAugmentedTape R g i
  let D := fun x => (referenceActionState R g x i).found
  let B := fun x => erTriangleFree (R\D x) x
  let w := fun x => eventProb p (erTriangleFree (R\D x))
  change pushMass (f∘τ) (tiltedMass p (vetoWeight B))=pushMass (f∘τ) (tiltedMass p w)
  apply tilted_projected_eq_of_fibers p _ _ τ f
  intro a
  by_cases ha : ∃ x,τ x=a
  · obtain ⟨x,hx⟩ := ha
    have hwr (y) (hy : τ y=a) : w y=w x := by
      have ht : τ y=τ x := hy.trans hx.symm
      have he := referenceActionState_known R g i y x (congrArg Prod.fst ht)
      simp [w,D,he]
    have HL :
        (∑ y∈univ.filter (fun y => τ y=a),p.mass y*vetoWeight B y)=
          eventProb p (fun y => τ y=a∧B y) := by
      unfold eventProb
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases h : τ y=a <;> by_cases hb : B y <;> simp [h,hb,vetoWeight]
    have HR : (∑ y∈univ.filter (fun y => τ y=a),p.mass y*w y)=
        eventProb p (fun y => τ y=a)*w x := by
      rw [eventProb,Finset.sum_mul,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hy : τ y=a <;> simp [hy,hwr y]
    rw [HL,HR,←hx]
    exact reference_action_residual_TF R g q hp hq x i
  · have hEmp : univ.filter (fun y => τ y=a)=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro y hy
      exact ha ⟨y,(mem_filter.mp hy).2⟩
    simp [hEmp]

end
end JSP960.CriticalQuery.Reference
