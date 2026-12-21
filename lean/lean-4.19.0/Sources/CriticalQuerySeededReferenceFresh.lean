module

public import CriticalQuerySeededReferenceClock
@[expose] public section
namespace JSP960.CriticalQuery.Reference
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem seeded_reference_fifo_next_birth_row_iid
    (R : Finset V) (roots : List V) (n : ℕ) (q : ℝ) (hp : 0<q) (hq : q<1)
    (x : Finset V→Bool) (v : V) (S : Finset V) (hv : v∉S) :
    let F := seededReferenceFIFO R
    let s := seededReferenceStart roots
    let t := F.run x n s
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := F.readTrace x n s
    t.scan=none → v∉t.processed → Disjoint S t.processed →
    ∀ B : ((↥S)→Bool)→Prop,
      eventProb p (fun y => F.readTrace y n s=T ∧ B (fun u : ↥S => y {v,u.val})) /
        eventProb p (fun y => F.readTrace y n s=T) =
        eventProb (bitField (E:=↥S) q hp.le hq.le) B := by
  dsimp only
  intro hScan hvP hSP B
  let F := seededReferenceFIFO R
  let s := seededReferenceStart roots
  let U := referenceRowEdges v S
  let P := (univ : Finset (Finset V))\U
  let f := referenceRowEquiv v S hv
  have hU : ∀ e∈U,Disjoint e (F.run x n s).processed := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    apply disjoint_left.mpr
    intro w hwe hwp
    rcases mem_insert.mp hwe with rfl|he
    · exact hvP hwp
    · rw [mem_singleton.mp he] at hwp
      exact disjoint_left.mp hSP hu hwp
  have hAll : ∀ e b,(e,b)∈F.readTrace x n s→e∈P := by
    intro e b he
    refine mem_sdiff.mpr ⟨mem_univ _,fun hUe => ?_⟩
    obtain ⟨u,hu,hr⟩ := referenceFIFO_every_read_has_reached_endpoint R [] (R.card+1) n x s e b
      (reference_birth_trace_in_ref R [] (R.card+1) n x s e b he)
    rw [←reference_birth_run_eq R []] at hr
    change u∈(F.run x n s).processed ∨ ∃ todo,(F.run x n s).scan=some (u,todo) at hr
    have hPu : u∈(F.run x n s).processed := by
      rcases hr with h|⟨_,h⟩
      · exact h
      · rw [hScan] at h
        simp at h
    exact disjoint_left.mp (hU e hUe) hu hPu
  let D (w : {e // e∉P}→Bool) := B (w∘f)
  have H := reference_trace_remainder_conditional F x s n P hAll q hp.le hq.le D
    (eventProb_of_positive_atom _ _ x rfl (er_bit_atom_positive hp hq x))
  have heq (y : Finset V→Bool) : D (fun e => y e.val) = B (fun u : ↥S => y {v,u.val}) := rfl
  simp only [heq] at H
  exact H.trans (reference_bitfield_reindex f q hp.le hq.le B)

#print axioms seeded_reference_fifo_next_birth_row_iid
end
end JSP960.CriticalQuery.Reference
