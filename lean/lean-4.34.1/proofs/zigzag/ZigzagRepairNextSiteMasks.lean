module

public import ZigzagTransAssembly
public import ZigzagTransSites
@[expose] public section

/-! An admissible placement with an active witness satisfies the
one-hole legality required by the separation theorem. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

theorem site_legal {Z : Finset (Label n (c+1))} (hp : P ∈ parts V (c+1) k)
    {σ : Equiv.Perm V} (hs : σ ∈ sites Z V P) :
    ∀ A ∈ rename σ.symm P, Transition.legal Z A := by
  intro A ha
  have sub : A ⊆ V :=
    mem_powerset.mp (mem_filter.mp (mem_powerset.mp
      (mem_filter.mp (Slots.legal σ.symm hp)).1 ha)).1
  have eq : inside A ∩ sector Z V = inside A ∩ Zigzag.holes Z := by
    rw [sector,inter_comm (Zigzag.holes Z),←inter_assoc,inter_eq_left.mpr (Cover.mono_inside sub)]
  unfold Transition.legal
  rw [←eq]
  exact (sites_good hs).2 A ha

theorem trial_split (a d : Trial G (c+1) K room) (w : SlotScale c m D)
    {σ : a.Site} {τ : d.Site} (hσ : σ ∈ sites (seen G (c+1)) a.V a.P)
    (hτ : τ ∈ sites (seen G (c+1)) d.V d.P)
    {e z : Entry G (c+1) K g} (he : e.P = a.blocksAt σ) (hz : z.P = d.blocksAt τ)
    (X : Graph n) (ea : e.active m D X) (za : z.active m D X) :
    a.closePairs d m D σ τ ∨ a.farPairs d m D σ τ := by
  have le : ∀ A ∈ e.P, Transition.legal (seen G (c+1)) A := by
    rw [he]
    exact site_legal a.partition hσ
  have lz : ∀ A ∈ z.P, Transition.legal (seen G (c+1)) A := by
    rw [hz]
    exact site_legal d.partition hτ
  have sep := ea.1.separated za.1 e.shape z.shape w.mpos le lz ea.2 za.2
  rw [he,hz] at sep
  exact or_iff_not_imp_left.mpr fun h => ⟨sep,not_lt.mp fun t => h ⟨sep,t⟩⟩

#print axioms trial_split
end Transition

end Response.Zigzag.Replica.FibreRepair
