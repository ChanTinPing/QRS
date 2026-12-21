module

public import CriticalQueryReferenceFIFORowFresh
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem reference_bitfield_reindex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A≃B) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (D : (A→Bool)→Prop) :
    eventProb (bitField (E:=B) q hp hq) (fun w => D (w∘f))=
      eventProb (bitField (E:=A) q hp hq) D := by
  classical
  unfold eventProb
  let g : (B→Bool)≃(A→Bool) :=
    ⟨fun w => w∘f,fun w => w∘f.symm,by intro w; funext b; simp,by intro w; funext a; simp⟩
  apply Fintype.sum_equiv g
  intro w
  have H : (bitField (E:=B) q hp hq).mass w=(bitField (E:=A) q hp hq).mass (g w) := by
    exact (Fintype.prod_equiv f (fun a => bernWeight q (w (f a)))
      (fun b => bernWeight q (w b)) (by intro; rfl)).symm
  change (if D (g w) then _ else _) = (if D (g w) then _ else _)
  rw [H]

def referenceRowEdges (v : V) (S : Finset V) : Finset (Finset V) := S.image (fun u => {v,u})

def referenceRowEquiv (v : V) (S : Finset V) (hv : v∉S) :
    (↥S) ≃ {e // e∉((univ : Finset (Finset V))\referenceRowEdges v S)} := by
  classical
  let F (u : ↥S) : {e // e∉((univ : Finset (Finset V))\referenceRowEdges v S)} :=
    ⟨{v,u.val},fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ u.prop)⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b hab
    have h : ({v,a.val}:Finset V)={v,b.val} := congrArg Subtype.val hab
    have ha : a.val∈({v,b.val}:Finset V) := h ▸ (by simp)
    rcases mem_insert.mp ha with ha|ha
    · exact (hv (ha ▸ a.prop)).elim
    · exact Subtype.ext (mem_singleton.mp ha)
  · intro e
    have he : e.val∈referenceRowEdges v S := by
      by_contra h
      exact e.prop (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    obtain ⟨u,hu,heq⟩ := mem_image.mp he
    exact ⟨⟨u,hu⟩,Subtype.ext heq⟩

/-- Joint iid row of edge bits indexed directly by the actual prospective
birth labels. The scan is at a physical row boundary, and the row
center is not yet processed. No graph atoms are conditioned on silently. -/
theorem reference_fifo_next_birth_row_iid
    (R : Finset V) (roots : List V) (cap n : ℕ) (q : ℝ) (hp : 0<q) (hq : q<1)
    (x : Finset V→Bool) (v : V) (S : Finset V) (hv : v∉S) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := F.readTrace x n refFIFOStart
    t.scan=none → v∉t.processed → Disjoint S t.processed →
    ∀ B : ((↥S)→Bool)→Prop,
      eventProb p (fun y => F.readTrace y n refFIFOStart=T ∧ B (fun u : ↥S => y {v,u.val})) /
        eventProb p (fun y => F.readTrace y n refFIFOStart=T) =
        eventProb (bitField (E:=↥S) q hp.le hq.le) B := by
  dsimp only
  intro hScan hvP hSP B
  let F := referenceFIFO R roots cap
  let U := referenceRowEdges v S
  let P := (univ : Finset (Finset V))\U
  let f := referenceRowEquiv v S hv
  have hU : ∀ e∈U,Disjoint e (F.run x n refFIFOStart).processed := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    apply disjoint_left.mpr
    intro w hwe hwp
    rcases mem_insert.mp hwe with rfl|he
    · exact hvP hwp
    · rw [mem_singleton.mp he] at hwp
      exact disjoint_left.mp hSP hu hwp
  let D (w : {e // e∉P}→Bool) := B (w∘f)
  have H := reference_fifo_pending_row_product R roots cap n q hp hq x U hScan hU D
  have heq (y : Finset V→Bool) : D (fun e => y e.val) = B (fun u : ↥S => y {v,u.val}) := rfl
  simp only [heq] at H
  exact H.trans (reference_bitfield_reindex f q hp.le hq.le B)

end
end JSP960.CriticalQuery.Reference
