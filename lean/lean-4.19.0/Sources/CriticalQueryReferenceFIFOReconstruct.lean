module

public import CriticalQueryReferenceFIFOFullKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Every internal or crossing edge of the discovered set is actually
present in the trace as a read label, even when its value is false. -/
theorem reference_fifo_empty_has_every_incident_read (R : Finset V) (roots : List V)
    (cap n : ℕ) (x : Finset V→Bool) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    t.queue=[] → t.scan=none →
    ∀ v∈t.found, ∀ u∈R,u≠v→
      ({v,u},x {v,u})∈F.readTrace x n refFIFOStart := by
  dsimp only
  intro hQ hS v hv u hu hne
  let F := referenceFIFO R roots cap
  let e : Finset V := {v,u}
  let y := Function.update x e (!x e)
  by_contra hMiss
  have hTrace : F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart := by
    apply (F.trace_fiber_iff x y n refFIFOStart).mpr
    intro j b hj
    have hjv := F.trace_sound x n refFIFOStart j b hj
    have hjne : j≠e := by
      intro h
      subst j
      subst b
      exact hMiss hj
    exact (Function.update_of_ne hjne _ _).trans hjv
  have hs := referenceFIFO_found_edges_determined_by_empty_tape R roots cap n x y hTrace.symm
    hQ hS v hv u hu hne
  change x e=y e at hs
  unfold y at hs
  rw [Function.update_self] at hs
  cases h : x e <;> simp [h] at hs

def referenceTapeBit (T : List (Finset V×Bool)) (e : Finset V) : Bool :=
  ((T.find? (fun eb => decide (eb.1=e))).map Prod.snd).getD false

theorem reference_tapeBit_eq_of_read {State : Type*} (F : AnchoredExposure V (Finset V) State)
    (x : Finset V→Bool) (s : State) (n : ℕ) (e : Finset V) (he : (e,x e)∈F.readTrace x n s) :
    referenceTapeBit (F.readTrace x n s) e=x e := by
  unfold referenceTapeBit
  cases h : (F.readTrace x n s).find? (fun eb => decide (eb.1=e)) with
  | none =>
    exact ((List.find?_eq_none.mp h _ he) (by simp)).elim
  | some ab =>
    have hab := List.mem_of_find?_eq_some h
    have hkey : ab.1=e := of_decide_eq_true (List.find?_some (p := fun eb : Finset V×Bool => decide (eb.1=e)) h)
    have hx := F.trace_sound x n s ab.1 ab.2 hab
    exact (hkey ▸ hx).symm

theorem reference_fifo_empty_tapeBit_correct (R : Finset V) (roots : List V)
    (cap n : ℕ) (x : Finset V→Bool) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    t.queue=[] → t.scan=none →
    ∀ v∈t.found, ∀ u∈R,u≠v→
      referenceTapeBit (F.readTrace x n refFIFOStart) {v,u}=x {v,u} := by
  dsimp only
  intro hQ hS v hv u hu hne
  exact reference_tapeBit_eq_of_read _ x _ n _
    (reference_fifo_empty_has_every_incident_read R roots cap n x hQ hS v hv u hu hne)

end
end JSP960.CriticalQuery.Reference
