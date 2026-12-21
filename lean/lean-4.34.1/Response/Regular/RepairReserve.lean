module

public import Response.Regular.RepairMove
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair.Move

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W} (m : Move src R U q i j)

include m

theorem still {x : V} (old : quiet src R U q x) (a : x ≠ src j) (b : x ≠ src (q j)) :
    quiet src R U (switched q i j) x := by
  intro u hu e
  have t : u ≠ i := by intro r; exact old _ m.im ((congrArg src r.symm).trans e) m.active
  have z : u ≠ q i := by intro r; exact old _ (m.stays _ m.im) ((congrArg src r.symm).trans e) m.other
  have d : u ≠ j := fun r => a (e.symm.trans (congrArg src r))
  have g : u ≠ q j := fun r => b (e.symm.trans (congrArg src r))
  rw [m.fixed t z d g]
  exact old u hu e

theorem reserve_step {d : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d) :
    (reserve src R U q).card ≤ (reserve src R U (switched q i j)).card + 4*d := by
  let S := sockets src U (src j) ∪ sockets src U (src (q j))
  have cap : S.card ≤ 2*d := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (deg _) (deg _))
  have sub : reserve src R U q ⊆ reserve src R U (switched q i j) ∪ (S ∪ S.image q) := by
    intro u hu
    obtain ⟨a,b,c⟩ := mem_filter.mp hu
    by_cases h : u ∈ S
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases t : q u ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,t,m.turn u⟩))
    have z (v) (hv : v ∈ U) (l : v ∉ S) : src v ≠ src j ∧ src v ≠ src (q j) :=
      ⟨fun e => l (mem_union_left _ (mem_filter.mpr ⟨hv,e⟩)),
        fun e => l (mem_union_right _ (mem_filter.mpr ⟨hv,e⟩))⟩
    obtain ⟨x,y⟩ := z u a h
    obtain ⟨s,w⟩ := z (q u) (m.stays u a) t
    have d1 : u ≠ i := fun e => b _ m.im (congrArg src e.symm) m.active
    have d2 : u ≠ q i := fun e => b _ (m.stays _ m.im) (congrArg src e.symm) m.other
    refine mem_union_left _ (mem_filter.mpr ⟨a,m.still b x y,?_⟩)
    rw [m.fixed d1 d2 (fun e => x (congrArg src e)) (fun e => y (congrArg src e))]
    exact m.still c s w
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  exact (card_union_le _ _).trans ((Nat.add_le_add cap (card_image_le.trans cap)).trans
    (by omega))

end Response.Regular.Repair.Move
