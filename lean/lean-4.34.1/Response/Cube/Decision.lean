module

public import Response.Cube.Aligned
@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d : ℕ} {K : Finset (Edge d)} {e f : Edge d}
    {ρ : Ranking K} {C : Finset (Finset (Edge d))} {ω : Outcome d}
    {X Y : Space} {t : ℝ}

def place (ρ : Ranking K) (e : Edge d) : ℕ :=
  if h : e ∈ K then (ρ.symm ⟨e,h⟩).val else 0

theorem compare {x : K → ℝ} (ord : x ∈ orderedBy ρ) (he : e ∈ K) (hf : f ∈ K) :
    value x f < value x e ↔ place ρ f < place ρ e := by
  rw [agrees _ hf,agrees _ he,place,place,dite_eq_left hf,dite_eq_left he]
  have a := StrictMono.lt_iff_lt ord (a:=ρ.symm ⟨f,hf⟩) (b:=ρ.symm ⟨e,he⟩)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Fin.lt_def] using a

theorem place_iff (real : transcript K ρ C ω) (he : e ∈ K) (hf : f ∈ K)
    {l r : List (Edge d)} (eq : schedule (normalized ω) = l ++ e :: r) :
    f ∈ l ↔ place ρ f < place ρ e := by
  let u := fun a : K => ((ρ.symm a).val : ℝ)
  have ord : u ∈ orderedBy ρ := by
    intro i j hij
    simp [u]
    exact hij
  have sub : (fun a : K => value u a.val) = u := funext fun a => agrees _ a.property
  have m : (subsequence (normalized ω) K).Pairwise
      (fun i j => value u i < value u j) := by
    rw [normalized_restriction real.1.1,← rank_order,sub,real.2]
    exact ord
  exact (before_iff m he hf eq).trans (compare ord he hf)

def candidate (ρ : Ranking K) (e : Edge d) (j : Fin d) :=
  others e j ⊆ K ∧ ∀ f ∈ others e j, place ρ f < place ρ e

/-- Every direction was tested or leads back to a known later parent. -/
def Complete (ρ : Ranking K) (C : Finset (Finset (Edge d))) (e : Edge d) :=
  ∀ j ≠ e.val.1, others e j ⊆ K ∨
    (∀ ω, transcript K ρ C ω → ¬query (others e j) ω) ∨
    ∃ f ∈ others e j, f ∈ K ∧ place ρ e < place ρ f

theorem earlier_candidate (real : transcript K ρ C ω) (he : e ∈ K)
    (h : Complete ρ C e) {l r : List (Edge d)}
    (eq : schedule (normalized ω) = l ++ e :: r) {j : Fin d} (hj : j ≠ e.val.1) :
    (∀ f ∈ others e j, f ∈ l) ↔ candidate ρ e j := by
  constructor
  · intro all
    rcases h j hj with known|neg|⟨f,hf,known,later⟩
    · exact ⟨known,fun f h => (place_iff real he (known h) eq).mp (all f h)⟩
    · exact False.elim (neg ω real fun f hf => earlier_active ω (real.1.1 he) eq _ (all f hf))
    · exact False.elim ((not_lt.mpr later.le) ((place_iff real he known eq).mp (all f hf)))
  · exact fun h f hf => (place_iff real he (h.1 hf) eq).mpr (h.2 f hf)

theorem real_decision (real : transcript K ρ C ω) (he : e ∈ K)
    (h : Complete ρ C e) :
    e ∈ terminal (normalized ω) ↔ ∀ j ≠ e.val.1, candidate ρ e j →
      ¬others e j ⊆ terminal (normalized ω) := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem (mem_schedule (normalized ω) e)
  have nd := nodup_schedule (normalized ω)
  rw [eq] at nd
  have a : e ∈ terminal (normalized ω) ↔ ∀ j ≠ e.val.1, ¬others e j ⊆ run l := by
    rw [terminal,eq,step_result _ _ _ nd]
  have sub : ∀ f, f ∈ run l ↔ f ∈ l ∧ f ∈ terminal (normalized ω) := by
    intro f
    rw [terminal,eq]
    exact prefix_mem nd f
  rw [a]
  constructor
  · intro alive j hj can full
    exact alive j hj fun f hf => (sub f).mpr
      ⟨(earlier_candidate real he h eq hj).mpr can f hf,full hf⟩
  · intro scan j hj all
    exact scan j hj ((earlier_candidate real he h eq hj).mp fun f hf =>
      ((sub f).mp (all hf)).1) fun f hf => ((sub f).mp (all hf)).2

end Response.Cube.Ideal.Clock
