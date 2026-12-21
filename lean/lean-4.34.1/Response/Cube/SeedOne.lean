module

public import Response.Cube.AtRoots
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock
open _root_.Response.Cube.Ideal.Forest

variable {d B : ℕ} {M : Mode d} {t : ℝ}
    {P : Projection d} {s : Station M P.X t B}

theorem seed_one (hd : 4 ≤ d) (ht : 0 < t) (hu : t < 1) (depth : B+1 ≤ P.n)
    (size : M.group.card = 1) (initial : s.K.card ≤ M.base.card+2)
    (inside : ∀ e ∈ M.group, M.inside e)
    (openRows : ∀ e ∈ M.group, ∀ k ≠ e.val.1, s.pending (e,k))
    (live : s.ideal ⊆ (P.start ht hu.le).set)
    (f : M.group ≃ Fin 1)
    (clock : ∀ z, ∀ e : M.group, value (s.a.times z) e.val = (P.draw z).1.1)
    (supply : Bundle.Available s.a ⟨Route.rows d P.n,fun z => (P.draw z).1.2⟩) :
    s.run (P.task hd ht hu.le B 1) (samplingAt d ht hu) 0 := by
  let y := fun z => (P.draw z).1.2
  obtain ⟨a,fit,eq⟩ := rootChart (fun _ => y) s.known inside openRows
  apply at_roots hd ht hu depth size.ge (by omega) initial fit _ live
  · intro z
    refine ⟨⟨fun _ => false,fun _ _ _ => f.injective (Subsingleton.elim _ _),?_,clock z,?_⟩⟩
    · intro i
      exact ⟨fun ⟨_,e⟩ => .inl e.symm,fun h => ⟨f.symm 0,((h.resolve_right (by simp))).symm⟩⟩
    · intro e
      change a.rows e z = _
      rw [eq]
      rfl
  · let r : Bundle P.X := ⟨Route.rows d P.n,y⟩
    have e : a.resources + 0 = ([r] : List (Bundle P.X)) := by
      rw [add_zero,resources,eq,Fintype.sum_equiv f _ (fun _ => ({r} : Multiset (Bundle P.X)))
        (fun _ => rfl),Fin.sum_univ_one]
      rfl
    apply Station.Stock.of_list (l:=[r]) _ e.symm
    exact supply.change (Bundle.Gives.insertEmpty r)

end Response.Cube.Chart
