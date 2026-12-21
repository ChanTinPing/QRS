module

public import Response.Cube.Chart
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s : Station M X t B}

theorem choose (y : W → X.Ω → (row (subtree d n) m).Ω)
    (known : W ⊆ s.K) (inside : ∀ e ∈ W, M.inside e)
    (dirs : ∀ e : W, ∃ S : Finset (Fin d), S.card = m ∧
      (∀ k ∈ S, s.pending (e.val,k)) ∧
      ∀ k ≠ e.val.val.1, k ∉ S → ∃ f ∈ others e.val k, f ∈ s.K ∧ place s.ρ e.val < place s.ρ f) :
    ∃ a : Chart X W n m, a.Fits s ∧ a.rows = y := by
  choose S size p skip using dirs
  let g (e : W) := (Fintype.equivFinOfCardEq (α:=S e)
    (show Fintype.card (S e) = m by rw [Fintype.card_coe,size])).symm
  let a : Chart X W n m :=
    ⟨fun e i => (g e i).val,fun e i => (p e _ (g e i).property).proper,
      fun e _ _ eq => (g e).injective (Subtype.ext eq),y⟩
  refine ⟨a,⟨known,inside,fun j => p j.1 _ (g j.1 j.2).property,?_⟩,rfl⟩
  intro e k hk no
  apply skip e k hk
  intro mem
  obtain ⟨i,eq⟩ := (g e).surjective ⟨k,mem⟩
  exact no i (congrArg Subtype.val eq)

theorem rootChart (y : W → X.Ω → (Route.rows d n).Ω)
    (known : W ⊆ s.K) (inside : ∀ e ∈ W, M.inside e)
    (openRows : ∀ e ∈ W, ∀ k ≠ e.val.1, s.pending (e,k)) :
    ∃ a : Chart X W n (d-1), a.Fits s ∧ a.rows = y := by
  apply choose y known inside
  intro e
  refine ⟨univ.erase e.val.val.1,by simp [card_erase_of_mem],?_,?_⟩
  · exact fun _ h => openRows _ e.property _ (mem_erase.mp h).1
  · exact fun _ ne no => False.elim (no (mem_erase.mpr ⟨ne,mem_univ _⟩))

end Response.Cube.Chart
