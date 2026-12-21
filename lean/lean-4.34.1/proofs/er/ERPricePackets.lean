module

public import ERPriceTensor
public import ERPrefixPrice
@[expose] public section

/-! The two physical packets split into iid copies of a single star
and a single edge. The Boolean layout fixes the orientation. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

open ReportFixed

variable {A I : Type} [Fintype A] {k l : ℕ} (π : Stars l A k) (rev : A → A)

def leafPacket (j : Z l) : Packet A (Star l A k j) (j.val+1) :=
  ⟨π j,fun v i => rev (v i).tag⟩

def macroPacket (j : Z l) : Packet A (Tape l A k) (2*B l) :=
  ⟨tapes π j,fun v => rev ∘ starTags v⟩

def edgePacket (p : Probe.Law A) : Packet A A 2 :=
  ⟨p,fun a b => rev (if finTwoEquiv b then a else rev a)⟩

def patchPacket (p : Probe.Law A) (l : ℕ) : Packet A (Fin (B l) → A) (2*B l) :=
  ⟨iid p (Fin (B l)),fun v => rev ∘ Pairing.asks rev v ∘ (portLayout l).symm⟩

def starSection (j : Z l) (v : Tape l A k) (i : Fin (count j)) (b : Fin (j.val+1)) :=
  v ((positions j).symm (i,b))

theorem split_tape (j : Z l) :
    push (tapes π j) (starSection j) = iid (π j) (Fin (count j)) := by
  apply law_ext
  intro F
  rw [avg_push,tapes,starDraw,avg_push,iid_as_tensor]
  apply congrArg (avg _)
  funext w
  have he : starSection j (starTape j w) = w := by
    funext a b
    simp [starSection,starTape]
  rw [he]

variable [Fintype I] [Nonempty I] {p : Probe.Law A}
    (C : Centered (uniform I) p) (pos : ∀ a, 0 < p.w a)

include pos in
theorem macro_cost (j : Z l) :
    (macroPacket π rev j).readCost p.w (fun i => (C.row i).w) =
      count j * (leafPacket π rev j).readCost p.w (fun i => (C.row i).w) := by
  refine blocks_cost (leafPacket π rev j) _ ((positions j).symm.trans (portLayout l))
    (starSection j) (split_tape π j) ?_ C pos
  intro v i b
  simp [macroPacket,starTags,leafPacket,starSection]

include pos in
theorem patch_cost (l : ℕ) :
    (patchPacket rev p l).readCost p.w (fun i => (C.row i).w) =
      B l * (edgePacket rev p).readCost p.w (fun i => (C.row i).w) := by
  refine blocks_cost (edgePacket rev p) _
    ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans (portLayout l)) id ?_ ?_ C pos
  · apply law_ext
    intro f
    rw [avg_push]
    rfl
  · intro v i b
    simp [patchPacket,edgePacket,Pairing.asks]

#print axioms macro_cost
#print axioms patch_cost
end Response.ERLower.Macro
