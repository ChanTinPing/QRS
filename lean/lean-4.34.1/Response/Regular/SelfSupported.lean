module

public import Response.Regular.SelfShrink
public import Response.Regular.SelfCycleMean
@[expose] public section

open Finset Response.ER Response.ER.Warning Response.ER.Warning.Net
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V C : Type} [DecidableEq W] [Fintype W] [Fintype V] {U : Finset W}
    {R : W → W → Prop} {G : Net W V} {m : W → Option C}

def short (G : Net W V) (m : W → Option C) (J : ℕ) :=
  ∃ t : Finset W, Circuit.Supported G.back t ∧ (∀ i ∈ t, G.residual m i) ∧ t.card < J

theorem has_cycle (matchR : ∀ i, G.residual m i ↔ i ∈ U ∧ R i (G.rev i))
    {v : V} (hv : G.exposed m v) :
    (cyclic G.src R U G.rev).Nonempty := by
  obtain ⟨T,⟨a,ha,_⟩,h⟩ := hv
  let t := univ.filter T
  have hn : t.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let B := branch G.src R U G.rev
  obtain ⟨i,hi,least⟩ := exists_min_image t (fun i => (B (G.rev i)).card) hn
  obtain ⟨r,j,hj,d,ne⟩ := h i (mem_filter.mp hi).2
  obtain ⟨mi,ri⟩ := (matchR _).mp (reversed r)
  obtain ⟨mj,rj⟩ := (matchR _).mp (reversed (h _ hj).1)
  by_contra z
  have e : G.src (G.rev (G.rev i)) = G.src (G.rev j) := by rw [G.turn]; exact d.symm
  have n : G.rev j ≠ G.rev (G.rev i) := fun eq => ne (G.turn.injective eq)
  have w := shrink G.src R U G.rev G.turn (not_nonempty_iff_eq_empty.mp z)
    mi mj ri rj e n
  exact w.not_ge (least j (mem_filter.mpr ⟨mem_univ _,hj⟩))

theorem cycle_lower (matchR : ∀ i, G.residual m i ↔ i ∈ U ∧ R i (G.rev i))
    (free : ∀ i, G.rev i ≠ i) {v : V} (hv : G.exposed m v)
    {J : ℕ} (long : ¬ short G m J) : J ≤ (cyclic G.src R U G.rev).card := by
  let s := cyclic G.src R U G.rev
  have ne := has_cycle matchR hv
  by_contra! h
  apply long
  refine ⟨s.image G.rev,⟨ne.image _,?_⟩,?_,card_image_le.trans_lt h⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,e,d⟩ := cycle_step G.src R U G.rev G.turn (fun i _ => free i) hi
    refine ⟨G.rev j,mem_image_of_mem _ hj,?_,?_⟩
    · rw [Net.dst,G.turn]
      exact e.symm
    · exact fun eq => d (G.turn.injective eq)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact reversed ((matchR i).mpr ⟨(mem_filter.mp hi).1,cycle_active _ _ _ _ hi⟩)

end Response.Regular.SelfClass
