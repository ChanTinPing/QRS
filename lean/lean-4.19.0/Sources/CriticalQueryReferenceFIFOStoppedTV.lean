module

public import CriticalQueryReferenceFIFOStoppedSplice
public import CriticalQueryReferenceFIFOVeto
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V E S : Type*} [DecidableEq V]

theorem AnchoredExposure.readTrace_mem_mono (F : AnchoredExposure V E S) (x : E→Bool)
    (s : S) {m n : ℕ} (hm : m≤n) :
    ∀ z∈F.readTrace x m s,z∈F.readTrace x n s := by
  induction n generalizing m s with
  | zero =>
    have hm' : m=0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact fun _ h => h
  | succ n ih =>
    cases m with
    | zero => simp [AnchoredExposure.readTrace]
    | succ m =>
      have hn := Nat.le_of_succ_le_succ hm
      cases he : F.query s with
      | none =>
        simpa only [AnchoredExposure.readTrace,he,Option.elim] using ih (F.next x s) hn
      | some e =>
        simp only [AnchoredExposure.readTrace,he,Option.elim,List.mem_cons]
        intro z hz
        exact hz.imp_right (ih (F.next x s) hn z)

theorem reference_stopped_is_fixed_tape_function (F : AnchoredExposure V E S)
    (stop : ℕ→S→Prop) (H : ℕ) (s : S) :
    ∃ g : List (E×Bool)→ℕ×List (E×Bool),
      ∀ x,g (F.readTrace x H s)=referenceStoppedTape F stop H x s := by
  classical
  have hf (x y : E→Bool) (h : F.readTrace x H s=F.readTrace y H s) :
      referenceStoppedTape F stop H y s=referenceStoppedTape F stop H x s := by
    apply (reference_stop_fiber_iff F stop H x y s).mpr
    let n := referenceStopAt F stop H x s
    change F.readTrace y n s=F.readTrace x n s
    apply (F.trace_fiber_iff x y n s).mpr
    intro e b he
    exact (F.trace_fiber_iff x y H s).mp h.symm e b
      (F.readTrace_mem_mono x s (reference_stopAt_le F stop H x s) _ he)
  let g (L : List (E×Bool)) : ℕ×List (E×Bool) :=
    if h : ∃ x,F.readTrace x H s=L then referenceStoppedTape F stop H (Classical.choose h) s else (0,[])
  refine ⟨g,fun x => ?_⟩
  have h : ∃ y,F.readTrace y H s=F.readTrace x H s := ⟨x,rfl⟩
  simp only [g,dite_eq_left h]
  exact hf x (Classical.choose h) (Classical.choose_spec h).symm

variable [Fintype V]

theorem reference_fifo_late_empty_veto_tv (R : Finset V) (rootOrder : List V)
    (K start H : ℕ) (q C : ℝ) (hp : 0≤q) (hq : q≤1) (hR : 0<R.card) (hQ : q^3≤1/2)
    (hC : (R.card:ℝ)*q≤C) :
    let p := bitField (E:=Finset V) q hp hq
    let τ := fun x => referenceStoppedTape (referenceFIFO R rootOrder K)
      (refFIFOLateEmpty start) H x refFIFOStart
    let c₀ := Real.exp (-(C^3)/3)
    let e₀ := C^5/(R.card:ℝ)+C^3*(K:ℝ)/(2*(R.card:ℝ))
    e₀≤c₀/2 →
    EventTVBound (pushMass τ (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pushMass τ p.mass) (4*e₀/c₀) := by
  classical
  dsimp only
  intro hSmall
  obtain ⟨g,hg⟩ := reference_stopped_is_fixed_tape_function (referenceFIFO R rootOrder K)
    (refFIFOLateEmpty start) H refFIFOStart
  have h := reference_fifo_veto_sparse_tv R rootOrder K H q C hp hq hR hQ hC g hSmall
  have hEq : (g∘fun x => (referenceFIFO R rootOrder K).readTrace x H refFIFOStart) =
      (fun x => referenceStoppedTape (referenceFIFO R rootOrder K) (refFIFOLateEmpty start) H x refFIFOStart) :=
    funext hg
  rwa [hEq] at h

end
end JSP960.CriticalQuery.Reference
