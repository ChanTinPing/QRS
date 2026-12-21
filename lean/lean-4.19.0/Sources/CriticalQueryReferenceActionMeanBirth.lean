module

public import CriticalQueryReferenceActionVetoLoss
public import CriticalQueryReferenceActionDecode
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given the timestamped base tape (the supplemental readings do not
drive the schedule), a genuine birth pop has iid Bernoulli parent
edges in all undiscovered positions. The identity here is unnormalized. -/
theorem referenceAction_birth_indicator (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (i : ℕ) (x : Finset V→Bool)
    (v : V) (L : List V) (hQ : (referenceActionState R g x i).queue=v::L)
    (u : V) (hu : u∈R\(referenceActionState R g x i).found) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z := fun y => referenceActionTape R g i y=referenceActionTape R g i x
    eventProb p (fun y => Z y∧y {v,u}=true)=eventProb p Z*q := by
  classical
  dsimp only
  let s := referenceActionState R g x i
  let S := R\s.found
  let p := bitField (E:=Finset V) q hp.le hq.le
  let z : ↥S := ⟨u,hu⟩
  have hC := referenceActionState_clean R g x i
  have hvF : v∈s.found := by
    change s.queue=v::L at hQ
    rw [show s.found=s.processed∪s.queue.toFinset from hC.all,hQ]
    simp
  have hv : v∉S := fun he=>(mem_sdiff.mp he).2 hvF
  have hvP : v∉s.processed := by
    intro h
    have hV : v∈s.queue.toFinset := by simp [show s.queue=v::L from hQ]
    exact disjoint_left.mp hC.disjoint h hV
  have hS : Disjoint S s.processed := by
    apply disjoint_left.mpr
    intro v hv hvP
    apply (mem_sdiff.mp hv).2
    rw [show s.found=s.processed∪s.queue.toFinset from hC.all]
    exact mem_union_left _ hvP
  have H := reference_fifo_next_birth_row_iid R R.toList (R.card+1)
    (referenceActionTime R g x i) q hp hq x v S hv hC.scan hvP hS (fun a=>a z=true)
  dsimp only at H
  let Z := fun y => referenceActionTape R g i y=referenceActionTape R g i x
  have HE : (fun y=>(referenceFullFIFO R).readTrace y (referenceActionTime R g x i) refFIFOStart=
    (referenceFullFIFO R).readTrace x (referenceActionTime R g x i) refFIFOStart)=Z := by
    funext y
    have H := referenceActionTape_fiber R g i x y
    exact propext ⟨fun h => (H.mpr h.symm).symm,fun h=>(H.mp h.symm).symm⟩
  change eventProb p (fun y=> ((referenceFullFIFO R).readTrace y _ refFIFOStart=
    (referenceFullFIFO R).readTrace x _ refFIFOStart)∧y {v,u}=true) /
    eventProb p (fun y=> (referenceFullFIFO R).readTrace y _ refFIFOStart=
      (referenceFullFIFO R).readTrace x _ refFIFOStart) = _ at H
  have hAnd : (fun y=>(referenceFullFIFO R).readTrace y (referenceActionTime R g x i) refFIFOStart=
    (referenceFullFIFO R).readTrace x (referenceActionTime R g x i) refFIFOStart ∧ y {v,u}=true)=
    (fun y=>Z y∧y {v,u}=true) := by
    funext y
    rw [←congrFun HE y]
  rw [hAnd,HE] at H
  have hZ := eventProb_of_positive_atom p Z x rfl (er_bit_atom_positive hp hq x)
  have hBit : eventProb (bitField (E:=↥S) q hp.le hq.le) (fun a=>a z=true)=q := by
    have H := eventProb_all_present ({z}:Finset (↥S)) q hp.le hq.le
    have he : allPresent ({z}:Finset (↥S))=(fun a=>a z=true) := by
      funext a
      apply propext
      simp [allPresent]
    simpa only [he,card_singleton,pow_one] using H
  rw [hBit] at H
  exact ((div_eq_iff hZ.ne').mp H).trans (mul_comm _ _)

end
end JSP960.CriticalQuery.Reference
