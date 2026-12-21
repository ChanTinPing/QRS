module

public import Response.Regular.ExpansionBound
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

abbrev StarTape (V C : Type) (d : ℕ) := V → Fin d → Option C

def viable (x : StarTape V C d) := ∀ v, 1 ≤ (absent (hardSet C) (x v)).card
def centreTape (x : StarTape V C d) (v : V) := signal (x v)
def outTape (x : StarTape V C (d+1)) (s : V × Fin (d+1)) := signal (without (x s.1) s.2)
def inTape (G : Net (V × Fin d) V) (m : V × Fin d → Option C) : StarTape V C d :=
  fun v i => m (G.rev (v,i))

theorem signal_hard (x : Fin d → Option C) (hv : 1 ≤ (absent (hardSet C) x).card) (c : C) :
    signal x = some c ↔ ∀ a, (∀ i, x i ≠ some a) ↔ a = c := by
  rw [signal_spec x hv]
  change absent _ _ = {some c} ↔ _
  have eq (a : C) : some a ∈ absent (hardSet C) x ↔ (∀ i, x i ≠ some a) := by
    simp [absent,hardSet]
  constructor
  · intro h a
    rw [← eq,h]
    simp
  · intro h
    ext z
    cases z with
    | none => simp [absent,hardSet]
    | some a => rw [eq,h]; simp

theorem viable_iff (x : Fin d → Option C) :
    1 ≤ (absent (hardSet C) x).card ↔ ∃ a, ∀ i, x i ≠ some a := by
  change 0 < _ ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨l,h⟩ := mem_sdiff.mp hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp l
    exact ⟨a,fun i e => h (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩
  · rintro ⟨a,h⟩
    exact ⟨some a,by simp [absent,hardSet,h]⟩

omit [Fintype C] [DecidableEq C] in
theorem tape_allowed (G : Net (V × Fin d) V) (src : G.src = Prod.fst)
    (m : V × Fin d → Option C) (v : V) (c : C) :
    G.allowed m v c ↔ ∀ i, inTape G m v i ≠ some c := by
  refine ⟨fun a i => a _ ((G.dst_rev _).trans (by rw [src])),?_⟩
  intro p j hj
  obtain ⟨i,e⟩ : ∃ i, G.rev j = (v,i) := ⟨(G.rev j).2,Prod.ext
    (by simpa only [Net.dst,src] using hj) rfl⟩
  have t := p i
  unfold inTape at t
  rw [← e,G.turn] at t
  exact t

omit [Fintype C] [DecidableEq C] in
theorem tape_other (G : Net (V × Fin (d+1)) V) (src : G.src = Prod.fst)
    (m : V × Fin (d+1) → Option C) (v : V) (i : Fin (d+1)) (c : C) :
    G.other m (v,i) c ↔ ∀ j, without (inTape G m v) i j ≠ some c := by
  constructor
  · intro h j
    exact h _ ((G.dst_rev _).trans (by rw [src])) (G.turn.injective.ne
      (fun e => Fin.succAbove_ne i j (congrArg Prod.snd e)))
  · intro h z hz ne
    have e : G.rev z = (v,(G.rev z).2) := Prod.ext
      (by simpa only [Net.dst,src] using hz) rfl
    obtain ⟨j,ej⟩ := Fin.exists_succAbove_eq (show (G.rev z).2 ≠ i from fun w =>
      ne (by have l := e.trans (congrArg (Prod.mk v) w); rw [← l,G.turn]))
    have t := h j
    unfold without inTape at t
    rw [ej,← e,G.turn] at t
    exact t

end Response.Regular
