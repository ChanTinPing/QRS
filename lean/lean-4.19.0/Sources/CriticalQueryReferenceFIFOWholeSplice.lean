module

public import CriticalQueryReferenceFIFOReconstruct
public import CriticalQueryReferenceKernelAssembly
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def referenceSplice (P : Finset (Finset V)) (T : List (Finset V×Bool))
    (u : {e // e∉P}→Bool) (e : Finset V) : Bool := if h : e∉P then u ⟨e,h⟩ else referenceTapeBit T e

def refAdjacency (R : Finset V) (x : Finset V→Bool) (e : {e // e∈R.powersetCard 2}) : Bool :=
  x e.val

theorem reference_fifo_splice_eq (R : Finset V) (roots : List V) (cap n : ℕ) (x : Finset V→Bool) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let P := (univ : Finset (Finset V))\(R\t.found).powersetCard 2
    t.queue=[] → t.scan=none →
      refAdjacency R (referenceSplice P (F.readTrace x n refFIFOStart) (fun e => x e.val)) =
        refAdjacency R x := by
  dsimp only
  intro hQ hS
  funext e
  let F := referenceFIFO R roots cap
  let D := (F.run x n refFIFOStart).found
  let U := R\D
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  change referenceSplice P (F.readTrace x n refFIFOStart) (fun e => x e.val) e.val=x e.val
  by_cases heP : e.val∈P
  · have heD : ∃ v∈e.val,v∈D := by
      by_contra! h
      apply (mem_sdiff.mp heP).2
      exact mem_powersetCard.mpr
        ⟨fun v hv => mem_sdiff.mpr ⟨(mem_powersetCard.mp e.property).1 hv,h v hv⟩,
          (mem_powersetCard.mp e.property).2⟩
    obtain ⟨v,hve,hvd⟩ := heD
    obtain ⟨u,hu : e.val.erase v={u}⟩ := card_eq_one.mp (by
      rw [card_erase_of_mem hve,(mem_powersetCard.mp e.property).2])
    have hue : u∈e.val.erase v := by rw [hu]; simp
    have hp := mem_erase.mp hue
    have he : e.val={v,u} := by
      rw [← insert_erase hve,hu]
    have hUR := (mem_powersetCard.mp e.property).1 hp.2
    rw [referenceSplice,dite_eq_right (not_not_intro heP),he]
    exact reference_fifo_empty_tapeBit_correct R roots cap n x hQ hS v hvd u hUR hp.1
  · simp [referenceSplice,heP]

/-- Exact distribution of the entire adjacency given a good completed
fine tape in triangle-conditioned ER.  The continuation only samples
the untouched coordinates and then uses a deterministic tape decoder. -/
theorem reference_fifo_whole_adjacency_splice
    (R : Finset V) (roots : List V) (cap n : ℕ) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (x : Finset V→Bool)
    (hpos : 0<eventProb (bitField (E:=Finset V) q hp hq)
      (fun y => (referenceFIFO R roots cap).readTrace y n refFIFOStart=
        (referenceFIFO R roots cap).readTrace x n refFIFOStart)) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let T := F.readTrace x n refFIFOStart
    let U := R\t.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp hq
    let p₁ := bitField (E:={e // e∉P}) q hp hq
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=T
    t.queue=[] → t.scan=none → erTriangleFree (R∩t.found) x →
    0<eventProb p₁ A →
    ∀ B : ({e // e∈R.powersetCard 2}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
        eventProb p (fun y => Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y => A y∧B (refAdjacency R (referenceSplice P T y)))/eventProb p₁ A := by
  dsimp only
  intro hQ hS hTF hA B
  let F := referenceFIFO R roots cap
  let T := F.readTrace x n refFIFOStart
  let P := (univ : Finset (Finset V))\(R\(F.run x n refFIFOStart).found).powersetCard 2
  let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=T
  let B₁ (y : {e // e∉P}→Bool) := B (refAdjacency R (referenceSplice P T y))
  have H (y : Finset V→Bool) (hy : Z y) :
      B₁ (fun e => y e.val) ↔ B (refAdjacency R y) := by
    have hr := (F.trace_congr x y n refFIFOStart ((F.trace_fiber_iff x y n refFIFOStart).mp hy)).2
    have h := reference_fifo_splice_eq R roots cap n y (hr.symm ▸ hQ) (hr.symm ▸ hS)
    change F.readTrace y n refFIFOStart=T at hy
    change refAdjacency R (referenceSplice
      ((univ : Finset (Finset V))\(R\(F.run y n refFIFOStart).found).powersetCard 2)
      (F.readTrace y n refFIFOStart) (fun e => y e.val))=refAdjacency R y at h
    rw [hr,hy] at h
    change B (refAdjacency R (referenceSplice P T (fun e => y e.val)))↔B (refAdjacency R y)
    rw [h]
  have hEq : (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) =
      (fun y => Z y∧(erTriangleFree R y∧B₁ (fun e => y e.val))) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.1,(H y h.1).mpr h.2.2⟩,fun h => ⟨h.1,h.2.1,(H y h.1).mp h.2.2⟩⟩
  change eventProb _ (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) / _ = _
  rw [hEq]
  exact reference_fifo_full_veto_kernel_at_empty R roots cap n q hp hq x hpos hQ hS hTF hA B₁

end
end JSP960.CriticalQuery.Reference
