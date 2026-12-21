module

public import Response.SATGraph.Lottery
public import Response.SATGraph.Snapshot
public import Response.SATGraph.MissingPins
@[expose] public section

/-!
# Public record in the larger system

The role is a uniformly selected actual vacancy after observing the
graph. It reveals no further information given that graph. We carry the
entire posterior law of the hidden catalogue, not a separate distribution
for each port of the selected block.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

set_option maxHeartbeats 200000
namespace Slate
open Bipartite

/- The abstract Stage counts graphs with the classical left/right equality
tests; use the same decision procedure at the concrete specialization. -/
namespace SlotEquality
@[reducible] scoped instance (priority := 2000) decSlot {n b : ℕ} : DecidableEq (Slot n b) :=
  fun _ _ => Classical.propDecidable _

end SlotEquality
open scoped SlotEquality

abbrev Sheet (D J : Type) (n b t : ℕ) :=
  Slot n b × ((Fin n → D) × Graph (Ports n b)) × Window.Transcript J t

namespace Garden
variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D] [Fintype Γ]
    [Nonempty Γ] [Nonempty A] {n b m H t : ℕ} [NeZero H] [NeZero b] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d) (loc : Fin n ↪ Γ) (c : Bool)

abbrev Film (B : M.Safe n m H d) (Γ : Type) (t : ℕ) :=
  (stage B).Snap (Addr Γ A b) t

def gallery (t : ℕ) : Probe.Law (Film B Γ t) := (stage B).snapshot (M.test loc) (uniform _) t

def castLaw (s : Film B Γ t) := (stage B).lastLaw (M.test loc) (uniform _) s

def role (y : (stage B).Row) (i : Fin H) :=
  location ((stage B).numbering y c i).val

def showLive (t : ℕ) : Film B Γ t × Fin H ↪ Sheet D (Addr Γ A b) n b t where
  toFun z := (role B c z.1.1 z.2,z.1.1.val,z.1.2)
  inj' := by
    rintro ⟨⟨y,s⟩,i⟩ ⟨⟨z,u⟩,j⟩ h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    obtain ⟨hy,hs⟩ := Prod.mk.inj hy
    have he : y = z := Subtype.ext hy
    change s = u at hs
    change role B c y i = role B c z j at hx
    subst z
    subst s
    have hi := congrArg (nominate (n:=n) (b:=b) c) hx
    unfold role at hi
    rw [nominate_locate ((stage B).numbering y c i).property.1,
      nominate_locate ((stage B).numbering y c j).property.1] at hi
    rw [((stage B).numbering y c).injective (Subtype.ext hi)]

def live (t : ℕ) : Display (Film B Γ t × Fin H)
    (Sheet D (Addr Γ A b) n b t) (Fin n → X) where
  law := @cross (Film B Γ t) (Fin H) _ _ (gallery B loc t) (uniform (Fin H))
  emit := showLive B c t
  answer z := push (castLaw B loc z.1) (fun w => (stage B).raw w.val)

variable [NeZero n]

theorem live_raw (t : ℕ) (g : Sheet D (Addr Γ A b) n b t → (Fin n → X) → ℝ) :
    (live B loc c t).raw g =
      avg (stage B).prior (fun w =>
        avg (lottery ((stage B).state w).adj c) (fun p =>
          avg (iid (uniform _) (Fin t)) fun a =>
            g (p,(stage B).publicRow w,replies (fun j => M.test loc j ((stage B).raw w)) a)
            ((stage B).raw w))) := by
  let F := fun y : (Fin n → D) × Graph (Ports n b) =>
    fun x : Window.Transcript (Addr Γ A b) t => fun w : (stage B).Hidden =>
      avg (lottery y.2 c) fun p => g (p,y,x) ((stage B).raw w)
  refine Eq.trans ?_ ((Bipartite.Stage.snapshot_raw (stage B) (M.test loc) (uniform _) t F).trans ?_)
  · simp only [Display.raw,live,cross,avg_joint,avg_push,castLaw,gallery]
    apply congrArg (avg _)
    funext s
    rw [Probe.swap]
    exact (lottery_number _ _ ((stage B).numbering s.1 c)
      (fun p => avg (castLaw B loc s) fun w => g (p,s.1.val,s.2) ((stage B).raw w.val))).symm
  · unfold F
    apply congrArg (avg _)
    funext w
    rw [Probe.swap]
    rfl

end Garden
end Slate

end Response.SATGraph
