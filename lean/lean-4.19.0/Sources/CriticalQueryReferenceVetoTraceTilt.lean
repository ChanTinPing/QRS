module

public import CriticalQueryReferenceVetoWeight
public import CriticalQueryReferenceVetoFibers
public import CriticalQueryReferenceVetoStability
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section

variable {V State β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

theorem reference_residual_tilt_projected
    (F : AnchoredExposure V (Finset V) State) (hF : ∀ e,F.vertices e=e)
    (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1) (n : ℕ) (s : State)
    (g : List (Finset V×Bool)→β) :
    let p := bitField (E:=Finset V) q hp hq
    let τ := fun x => F.readTrace x n s
    let A := vetoWeight (fun x => erTriangleFree (R\F.discovered (F.run x n s)) x)
    let w := fun x => eventProb p (erTriangleFree (R\F.discovered (F.run x n s)))
    pushMass (g∘τ) (tiltedMass p A)=pushMass (g∘τ) (tiltedMass p w) := by
  classical
  dsimp only
  let p := bitField (E:=Finset V) q hp hq
  let τ := fun x => F.readTrace x n s
  let B := fun x => erTriangleFree (R\F.discovered (F.run x n s)) x
  let w := fun x => eventProb p (erTriangleFree (R\F.discovered (F.run x n s)))
  change pushMass (g∘τ) (tiltedMass p (vetoWeight B))=pushMass (g∘τ) (tiltedMass p w)
  apply tilted_projected_eq_of_fibers p _ _ τ g
  intro a
  by_cases ha : ∃ x,τ x=a
  · obtain ⟨x,hx⟩ := ha
    have hwr (y) (hy : τ y=a) : w y=w x := by
      have ht : τ y=τ x := hy.trans hx.symm
      have he := (F.trace_congr x y n s ((F.trace_fiber_iff x y n s).mp ht)).2
      simp [w,he]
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
      rw [eventProb,Finset.sum_mul]
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hy : τ y=a <;> simp [hy,hwr y]
    rw [HL,HR,←hx]
    by_cases hPos : 0<eventProb p (fun y => τ y=τ x)
    · exact er_veto_exact_after_fixed_trace F hF R q hp hq x n s hPos
    · have hZero : eventProb p (fun y => τ y=τ x)=0 :=
        le_antisymm (le_of_not_gt hPos) (eventProb_nonneg p _)
      rw [hZero,zero_mul]
      refine le_antisymm ?_ (eventProb_nonneg p _)
      exact (eventProb_mono p _ _ (fun y h => h.1)).trans_eq hZero
  · have hEmp : univ.filter (fun y => τ y=a)=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro y hy
      exact ha ⟨y,(mem_filter.mp hy).2⟩
    simp [hEmp]

end
end JSP960.CriticalQuery.Reference
