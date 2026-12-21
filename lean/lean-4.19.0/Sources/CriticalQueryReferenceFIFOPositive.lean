module

public import CriticalQueryReferenceFIFOWholeSplice
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem eventProb_of_positive_atom {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (A : Ω→Prop) (x : Ω) (hA : A x) (hx : 0<p.mass x) :
    0<eventProb p A := by
  classical
  refine hx.trans_le ?_
  unfold eventProb
  calc
    p.mass x = (if A x then p.mass x else 0) := by simp [hA]
    _ ≤ _ := single_le_sum (f := fun y => if A y then p.mass y else 0)
      (fun y _ => by dsimp only; split <;> simp [p.nonneg]) (mem_univ x)

theorem er_bit_atom_positive {q : ℝ} (hp : 0<q) (hq : q<1) (x : E→Bool) :
    0<(bitField q hp.le hq.le).mass x := by
  change 0<∏ e,bernWeight q (x e)
  apply prod_pos
  intro e _
  cases h : x e
  · simpa [bernWeight,h] using (sub_pos.mpr hq)
  · simpa [bernWeight,h] using hp

omit [Fintype E] [DecidableEq E] in
/-- Neither tape support nor the residual conditioning denominator
needs a separate hypothesis in the nondegenerate reference regime. -/
theorem reference_fifo_whole_adjacency_splice_nonzero
    (R : Finset V) (roots : List V) (cap n : ℕ) (q : ℝ) (hp : 0<q) (hq : q<1)
    (x : Finset V→Bool) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let T := F.readTrace x n refFIFOStart
    let U := R\t.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp.le hq.le
    let p₁ := bitField (E:={e // e∉P}) q hp.le hq.le
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=T
    t.queue=[] → t.scan=none → erTriangleFree (R∩t.found) x →
    ∀ B : ({e // e∈R.powersetCard 2}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
        eventProb p (fun y => Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y => A y∧B (refAdjacency R (referenceSplice P T y)))/eventProb p₁ A := by
  dsimp only
  intro hQ hS hTF B
  let F := referenceFIFO R roots cap
  let U := R\(F.run x n refFIFOStart).found
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  have hZ : 0<eventProb (bitField (E:=Finset V) q hp.le hq.le)
      (fun y => F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart) :=
    eventProb_of_positive_atom _ _ x rfl (er_bit_atom_positive hp hq x)
  have hZero : erTriangleFree U (inflateRemainder P (fun _ => false)) := by
    intro t ht hT
    have hCard := triangleMask_card ht
    obtain ⟨e,he⟩ := card_pos.mp (by rw [hCard]; decide)
    have he' : (inflateRemainder P (fun _ => false)) e=true := hT e he
    unfold inflateRemainder at he'
    split at he' <;> contradiction
  have hA : 0<eventProb (bitField (E:={e // e∉P}) q hp.le hq.le)
      (fun y => erTriangleFree U (inflateRemainder P y)) :=
    eventProb_of_positive_atom _ _ _ hZero (er_bit_atom_positive hp hq _)
  exact reference_fifo_whole_adjacency_splice R roots cap n q hp.le hq.le x hZ hQ hS hTF hA B

end
end JSP960.CriticalQuery.Reference
