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

theorem seed_pair (hd : 4 ≤ d) (ht : 0 < t) (hu : t < 1) (depth : B+1 ≤ P.n)
    (size : M.group.card = 2) (initial : s.K.card ≤ M.base.card+2)
    (inside : ∀ e ∈ M.group, M.inside e)
    (openRows : ∀ e ∈ M.group, ∀ k ≠ e.val.1, s.pending (e,k))
    (live : s.ideal ⊆ (P.start ht hu.le).set)
    (f : M.group ≃ Fin 2)
    (clock : ∀ z, ∀ e : M.group,
      value (s.a.times z) e.val = labelTwo f ((P.draw z).1.1,(P.draw z).2.1) e)
    (supply : Bundle.Available s.a ⟨desc d P.n,fun z => rowsOf (P.draw z)⟩) :
    s.run (P.task hd ht hu.le B 2) (samplingAt d ht hu) 0 := by
  let y : Fin 2 → P.X.Ω → (Route.rows d P.n).Ω :=
    ![fun z => (P.draw z).1.2,fun z => (P.draw z).2.2]
  obtain ⟨a,fit,eq⟩ := rootChart (fun e => y (f e)) s.known inside openRows
  apply at_roots hd ht hu depth (by omega) size.le initial fit _ live
  · intro z
    let id := fun e => decide (f e = 1)
    have inj : Function.Injective id := by
      intro e l h
      apply f.injective
      unfold id at h
      generalize f e = x at h ⊢
      generalize f l = x' at h ⊢
      fin_cases x <;> fin_cases x' <;> first | rfl | contradiction
    refine ⟨⟨id,inj,?_,?_,?_⟩⟩
    · intro i
      cases i
      · exact iff_of_true ⟨f.symm 0,by simp [id]⟩ (.inl rfl)
      · exact iff_of_true ⟨f.symm 1,by simp [id]⟩ (.inr (by decide))
    · intro e
      rw [clock,labelTwo]
      unfold id
      generalize f e = i
      fin_cases i <;> rfl
    · intro e
      change a.rows e z = _
      rw [eq]
      change y (f e) z = _
      unfold id
      generalize f e = i
      fin_cases i <;> rfl
  · let r := fun i => (⟨Route.rows d P.n,y i⟩ : Bundle P.X)
    have e : a.resources + 0 = ([r 0,r 1] : List (Bundle P.X)) := by
      rw [add_zero,resources,eq,Fintype.sum_equiv f _ (fun i => ({r i} : Multiset (Bundle P.X)))
        (fun _ => rfl),Fin.sum_univ_two]
      rfl
    apply Station.Stock.of_list (l:=[r 0,r 1]) _ e.symm
    exact supply.change (Bundle.Gives.right (r 0) (Bundle.Gives.insertEmpty (r 1)))

end Response.Cube.Chart
