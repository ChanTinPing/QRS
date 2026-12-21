module

public import CriticalQueryReferenceCategoricalBatch
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V E S : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

theorem reference_pinned_trace_unseen_product
    (F : AnchoredExposure V E S) (x : E→Bool) (s : S) (n : ℕ)
    (L P : Finset E) (hL : L⊆P)
    (hF : ∀ e b,(e,b)∈F.readTrace x n s→e∈P)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (B : ({e // e∉P}→Bool)→Prop) :
    let p := bitField (E:=E) q hp.le hq.le
    let Z (y : E→Bool) := F.readTrace y n s=F.readTrace x n s ∧ ∀ e∈L,y e=x e
    eventProb p (fun y => Z y∧B (fun e => y e.val)) / eventProb p Z =
      eventProb (bitField (E:={e // e∉P}) q hp.le hq.le) B := by
  dsimp only
  let p := bitField (E:=E) q hp.le hq.le
  let p₀ := bitField (E:=↥P) q hp.le hq.le
  let p₁ := bitField (E:={e // e∉P}) q hp.le hq.le
  let E₀ := split (fun e => e∈P)
  let Z (y : E→Bool) := F.readTrace y n s=F.readTrace x n s ∧ ∀ e∈L,y e=x e
  let A (w : ↥P→Bool) :=
    (∀ e b,(h : (e,b)∈F.readTrace x n s)→w ⟨e,hF e b h⟩=b) ∧
       ∀ e,(h : e∈L)→w ⟨e,hL h⟩=x e
  have hZ : Z=(fun y => A (E₀ y).1) := by
    funext y
    exact propext (and_congr_left' (F.trace_fiber_iff x y n s))
  have hD : eventProb p Z=eventProb p₀ A := by
    rw [hZ]
    exact eventProb_bit_restrict P q hp.le hq.le A
  have hPos : 0<eventProb p Z :=
    eventProb_of_positive_atom _ _ x ⟨rfl,fun _ _ => rfl⟩ (er_bit_atom_positive hp hq x)
  rw [hD] at hPos
  change eventProb p (fun y => Z y∧ B (E₀ y).2)/eventProb p Z=eventProb p₁ B
  rw [hD,hZ,eventProb_bit_split P q hp.le hq.le A B]
  exact mul_div_cancel_left₀ _ hPos.ne'

variable [Fintype V]

/-- Adjoin any exact recorded mark bits among already discovered
labels. At a physical row boundary, every proposed parent/old-active
to an unseen candidate position still has its original joint iid law.
The old mark exposure is fixed on each fine tape; it is not averaged
out nor conditioned on future candidate outcomes. -/
theorem reference_fifo_augmented_fresh_stencil
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool)
    (L U : Finset (Finset V)) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let P := (univ : Finset (Finset V))\U
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart ∧
      ∀ e∈L,y e=x e
    t.scan=none →
    (∀ e∈L,e⊆t.found) →
    (∀ e∈U,Disjoint e t.processed ∧ ∃ u∈e,u∉t.found) →
    ∀ B : ({e // e∉P}→Bool)→Prop,
      eventProb p (fun y => Z y∧B (fun e => y e.val)) /
        eventProb p Z=eventProb (bitField (E:={e // e∉P}) q hp.le hq.le) B := by
  dsimp only
  intro hScan hOld hNew B
  let F := referenceFIFO R roots cap
  let t := F.run x n refFIFOStart
  have hL : L⊆(univ : Finset (Finset V))\U := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ _,fun hu => ?_⟩
    obtain ⟨v,hv,hN⟩ := (hNew e hu).2
    exact hN (hOld e he hv)
  have hF : ∀ e b,(e,b)∈F.readTrace x n refFIFOStart→e∈(univ : Finset (Finset V))\U := by
    intro e b he
    refine mem_sdiff.mpr ⟨mem_univ _,fun hn => ?_⟩
    obtain ⟨v,hv,hR⟩ := referenceFIFO_every_read_has_reached_endpoint R roots cap n x refFIFOStart e b he
    have hP : v∈t.processed := by
      rcases hR with h|⟨_,ho⟩
      · exact h
      · rw [hScan] at ho; simp at ho
    exact disjoint_left.mp (hNew e hn).1 hv hP
  exact reference_pinned_trace_unseen_product F x refFIFOStart n L _ hL hF q hp hq B

end
end JSP960.CriticalQuery.Reference
