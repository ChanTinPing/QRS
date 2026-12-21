module

public import Response.Cube.Descend
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal

theorem Runs.cap_ae {X : Space} {d : ℕ} {E : Experiment X} {S : Sampling d}
    {G : Objective d} {D : Cell X} {c : ℝ} {K : Finset (Edge d)}
    {ρ : Ranking K} {C : Finset (Finset (Edge d))}
    (U : Region d) (ok : sound G (transcript K ρ C) U) (paid : G.paid c)
    (over : ∀ᵐ x ∂X.μ, x ∈ D.set → x ∈ E.excessive) :
    Runs E S G D (transcript K ρ C) c := by
  have ae : D.set =ᵐ[X.μ] D.set ∩ E.excessive := by
    filter_upwards [over] with x hx
    exact ⟨fun h => ⟨h,hx h⟩,fun h => h.1⟩
  have mass := measureReal_congr ae
  let F : Cell X := ⟨D.set ∩ E.excessive,D.meas.inter E.em,mass ▸ D.pos⟩
  have h : D.Split ({ρ} : Finset (Ranking K)) (fun _ => F) := by
    refine ⟨Finset.singleton_nonempty _,?_,?_,?_⟩
    · simp
    · simpa [F] using ae
    · intro σ _
      simpa [F] using mass.symm
  have e : rankCell K C {ρ} = transcript K ρ C := by
    funext ω
    simp [rankCell,transcript]
  rw [← e]
  apply Runs.reveal _ _ _ h
  intro σ hσ
  rw [Finset.mem_singleton.mp hσ]
  exact .cap U ok paid inter_subset_right

def goodTree (d : ℕ) : (n : ℕ) → (subtree d n).X.Ω → Prop
  | 0, x => 0 < x.1
  | n+1, x => 0 < x.1 ∧ ∀ j i, goodTree d n (x.2 j i)

theorem good_positive (d n : ℕ) (x : (subtree d n).X.Ω) (h : goodTree d n x) :
    0 < arrival d n x := by
  cases n
  · exact h
  · exact h.1

def goodRows (d n m : ℕ) (x : (row (subtree d n) m).Ω) := ∀ j i, goodTree d n (x j i)

theorem clear_zero (d n m : ℕ) (x : (row (subtree d n) m).Ω) (h : goodRows d n m x) :
    Route.clear (subtree d n) x 0 := by
  intro j all
  have u := (Clock.arrival_iff d n le_rfl (x j 0)).mp (all 0)
  exact not_le.mpr (good_positive d n _ (h j 0)) u.1

theorem rows_ae {d n : ℕ} (m : ℕ)
    (h : ∀ᵐ x ∂(subtree d n).X.μ, goodTree d n x) :
    ∀ᵐ x ∂(row (subtree d n) m).μ, goodRows d n m x := by
  unfold goodRows
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
  let X := (subtree d n).X
  exact ((measurePreserving_eval (fun _ : Fin 3 => X.μ) i).comp
    (measurePreserving_eval (fun _ : Fin m => (iid 3 X).μ) j)).quasiMeasurePreserving.ae h

theorem tree_ae (d n : ℕ) : ∀ᵐ x ∂(subtree d n).X.μ, goodTree d n x := by
  have p : ∀ᵐ x ∂uniform, 0 < x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
    exact hx.1
  induction n with
  | zero => exact (arrival_uniform d 0).quasiMeasurePreserving.ae p
  | succ n ih =>
    have q : Draw (subtree d (n+1)).X (row (subtree d n) (d-2)) Prod.snd :=
      measurePreserving_snd
    filter_upwards [(arrival_uniform d (n+1)).quasiMeasurePreserving.ae p,
      q.quasiMeasurePreserving.ae (rows_ae _ ih)] with x hx a
    exact ⟨hx,a⟩

end Response.Cube.Ideal
