module

public import Response.Regular.SupportCover
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C U : Type} {d : ℕ} [LinearOrder C] [Fintype U]
    {G : Net S V} {m : S → Option C} {h : V → Option C}
    {u : U → V} {f : U × Fin d → S} {a b : U → C}

def endpointSlot (e : Proposal U d) (i : Bool) := if i then sockR e else sockL e

theorem record_pair {e : Proposal U d} (he : e ∈ recorded G m f a b) (i : Bool) :
    G.rev (f (endpointSlot e i)) = f (endpointSlot e (!i)) := by
  have t := (mem_filter.mp he).2.2.1
  cases i
  · exact t
  · exact (congrArg G.rev t.symm).trans (G.turn _)

namespace SupportData
variable (D : SupportData G m h u f a b)
include D

theorem same_slot {e j : Proposal U d} (he : e ∈ recorded G m f a b)
    (hj : j ∈ recorded G m f a b) (l : sockL e = sockL j) : e = j := by
  have r := D.inj (((record_pair he false).symm.trans (congrArg G.rev (congrArg f l))).trans
    (record_pair hj false))
  change sockR e = sockR j at r
  have w := (mem_filter.mp he).2.2.2.1
  rw [r] at w
  have eq : e.1 = j.1 := Bool.eq_iff_iff.mpr (w.trans (mem_filter.mp hj).2.2.2.1.symm)
  exact Prod.ext eq (Prod.ext (congrArg (@Prod.fst U (Fin d)) l) (Prod.ext (congrArg (@Prod.fst U (Fin d)) r)
    (Prod.ext (congrArg (@Prod.snd U (Fin d)) l) (congrArg (@Prod.snd U (Fin d)) r))))

theorem not_swapped {e j : Proposal U d} (he : e ∈ recorded G m f a b)
    (hj : j ∈ recorded G m f a b) : sockL e ≠ sockR j := by
  intro l
  have r := D.inj (((record_pair he false).symm.trans (congrArg G.rev (congrArg f l))).trans
    (record_pair hj true))
  change sockR e = sockL j at r
  obtain ⟨_,h₁,_,h₂,h₃⟩ := mem_filter.mp he
  obtain ⟨_,g₁,_,g₂,g₃⟩ := mem_filter.mp hj
  have p := h₃ (h₂.mpr (r.symm ▸ g₁))
  rw [l,r] at p
  exact (not_lt_of_ge p.le) (g₃ (g₂.mpr (l ▸ h₁)))

theorem disjoint_record :
    Function.Injective (fun z : ↥(recorded G m f a b) × Bool =>
      endpointSlot z.1.val z.2) := by
  rintro ⟨⟨e,he⟩,i⟩ ⟨⟨j,hj⟩,t⟩ l
  cases i <;> cases t
  · exact Prod.ext (Subtype.ext (D.same_slot he hj l)) rfl
  · exact (D.not_swapped he hj l).elim
  · exact (D.not_swapped hj he l.symm).elim
  · have m := D.inj (((record_pair he true).symm.trans (congrArg G.rev (congrArg f l))).trans
      (record_pair hj true))
    exact Prod.ext (Subtype.ext (D.same_slot he hj m)) rfl

end SupportData
end Response.Regular
