module

public import Response.Regular.RepairMove
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W}

theorem red {a : W} (m : Move src R U q i j) (ha : a ∈ U) :
    switched q i j a ∈ U := by
  by_cases e : a = i
  · rw [e,m.left]
    exact m.jm
  by_cases f : a = q i
  · rw [f,m.right]
    exact m.stays _ m.jm
  by_cases g : a = j
  · rw [g,m.left']
    exact m.im
  by_cases h : a = q j
  · rw [h,m.right']
    exact m.stays _ m.im
  rw [m.fixed e f g h]
  exact m.stays _ ha

theorem leaf {a u : W} (turn : Function.Involutive q) (stays : ∀ b ∈ U, q b ∈ U)
    (rev : ∀ b c, R b c → R c b) (sep : src a ≠ src (q a))
    (unique : ∀ b ∈ U, R b (q b) → src b = src a → b = a)
    (h : u ∈ cyclic src R U q) : u ≠ a ∧ u ≠ q a := by
  have act := cycle_active _ _ _ _ h
  have e := (mem_filter.mp h).2
  rw [branch,ite_eq_left act] at e
  have t (z : u = a ∨ u = q a) (b) (hb : b ∈ rest U u (q u)) (r : R b (q b)) :
      src b ≠ src a ∧ src (q b) ≠ src a := by
    simp only [rest,mem_erase] at hb
    have d : b ≠ a ∧ b ≠ q a := by
      rcases z with z|z <;> rw [z] at hb
      · exact ⟨hb.2.1,hb.1⟩
      · rw [turn] at hb
        exact ⟨hb.1,hb.2.1⟩
    refine ⟨fun g => d.1 (unique b hb.2.2 r g),fun g => d.2 ?_⟩
    have c := unique (q b) (stays b hb.2.2) (by rw [turn]; exact rev b _ r) g
    exact (turn b).symm.trans (congrArg q c)
  constructor
  · intro z
    have a1 := (mem_filter.mp e).2 (fun v => v ≠ src a) (by rw [z]; exact sep.symm)
      (fun b hb r _ => (t (.inl z) b hb r).2)
    exact a1 (congrArg src z)
  · intro z
    have a1 := (mem_filter.mp e).2 (fun v => v = src a) (by rw [z,turn])
      (fun b hb r h => ((t (.inr z) b hb r).1 h).elim)
    exact sep (a1.symm.trans (congrArg src z))

end Response.Regular.Repair
