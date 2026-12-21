module

public import CriticalQueryReferenceFIFOStopping
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full reference graph splices at the actual first late empty
queue, on traces for which that boundary was reached before the forced
horizon.  No subsequent exposure or additional outcome is conditioned on. -/
theorem reference_fifo_first_late_empty_splice
    (R : Finset V) (roots : List V) (cap start H : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool) :
    let F := referenceFIFO R roots cap
    let stop := refFIFOLateEmpty (V:=V) start
    let n := referenceStopAt F stop H x refFIFOStart
    let t := F.run x n refFIFOStart
    let T := F.readTrace x n refFIFOStart
    let U := R\t.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp.le hq.le
    let p₁ := bitField (E:={e // e∉P}) q hp.le hq.le
    let Z (y : Finset V→Bool) :=
      referenceStoppedTape F stop H y refFIFOStart=referenceStoppedTape F stop H x refFIFOStart
    n<H → erTriangleFree (R∩t.found) x →
    ∀ B : ({e // e∈R.powersetCard 2}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
        eventProb p (fun y => Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y => A y∧B (refAdjacency R (referenceSplice P T y)))/eventProb p₁ A := by
  dsimp only
  intro hH hTF B
  let F := referenceFIFO R roots cap
  let stop := refFIFOLateEmpty (V:=V) start
  let n := referenceStopAt F stop H x refFIFOStart
  let Z (y : Finset V→Bool) :=
    referenceStoppedTape F stop H y refFIFOStart=referenceStoppedTape F stop H x refFIFOStart
  let Z₀ (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart
  have hEq : Z=Z₀ := funext (fun y => propext (reference_stop_fiber_iff F stop H x y refFIFOStart))
  obtain ⟨_,hQ,hS⟩ := reference_late_empty_if_unforced R roots cap start H x hH
  change eventProb _ (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
    eventProb _ (fun y => Z y∧erTriangleFree R y) = _
  rw [hEq]
  exact reference_fifo_whole_adjacency_splice_nonzero R roots cap n q hp hq x hQ hS hTF B

end
end JSP960.CriticalQuery.Reference
