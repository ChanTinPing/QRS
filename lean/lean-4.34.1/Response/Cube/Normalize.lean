module

public import Response.Cube.Process
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

abbrev Outcome (d : ℕ) := Order d × Finset (Edge d)
variable {d : ℕ}

/-- On a zero-mass pair, put the active labels first, preserving both
internal orders. This makes the prefix property pointwise while
leaving every sampled permutation intact. -/
def front (ω : Outcome d) :=
  ((schedule ω.1).filter fun e => decide (e ∈ ω.2)) ++
  ((schedule ω.1).filter fun e => !(decide (e ∈ ω.2)))

theorem front_perm (ω : Outcome d) : (front ω).Perm (schedule ω.1) :=
  List.filter_append_perm _ _

theorem schedule_inj : Function.Injective (@schedule d) := by
  intro a b e
  apply Equiv.ext
  intro x
  have h := congrArg (fun l => l[(Fintype.equivFin _ x).val]?) e
  simpa [schedule] using h

theorem schedule_of_list (l : List (Edge d)) (nd : l.Nodup)
    (len : l.length = Fintype.card (Edge d)) : ∃ π, schedule π = l := by
  let f : Fin (Fintype.card (Edge d)) → Edge d := fun i => l[i.val]'(by rw [len]; exact i.isLt)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (nd.getElem_inj_iff.mp h)
  let σ := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp⟩)
  refine ⟨(Fintype.equivFin _).trans σ,?_⟩
  apply List.ext_getElem
  · simp [schedule,len]
  intro i hi hi'
  simp [schedule,σ,f]

theorem front_exists (ω : Outcome d) : ∃ π, schedule π = front ω := by
  apply schedule_of_list
  · exact (front_perm ω).symm.nodup (nodup_schedule _)
  · rw [(front_perm ω).length_eq]
    simp [schedule]

def normalized (ω : Outcome d) := (front_exists ω).choose

theorem schedule_normalized (ω : Outcome d) : schedule (normalized ω) = front ω :=
  (front_exists ω).choose_spec

theorem normalized_take (π : Order d) (n : ℕ) :
    normalized (π,((schedule π).take n).toFinset) = π := by
  apply schedule_inj
  rw [schedule_normalized,front]
  let l := (schedule π).take n
  let r := (schedule π).drop n
  have e : schedule π = l ++ r := (List.take_append_drop n _).symm
  have nd := nodup_schedule π
  rw [e] at nd
  have dis := (List.nodup_append.mp nd).2.2
  let p := fun x => decide (x ∈ l.toFinset)
  have a : ∀ x ∈ l, p x = true := by simp [p]
  have b : ∀ x ∈ r, p x = false := by
    intro x hx
    simp [p]
    exact fun h => dis x h x hx rfl
  change (schedule π).filter p ++ (schedule π).filter (fun x => !(p x)) = _
  rw [e,List.filter_append,List.filter_append,List.filter_eq_self.mpr a,
    List.filter_eq_nil_iff.mpr (by simpa using b),List.filter_eq_nil_iff.mpr
      (by simpa using a),List.filter_eq_self.mpr (by simpa using b)]
  simp

private theorem all_pairs {α : Type} {s : List α} {R : α → α → Prop}
    (h : ∀ a ∈ s, ∀ b ∈ s, R a b) : s.Pairwise R :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => h _ (List.getElem_mem _) _ (List.getElem_mem _)

theorem earlier_active (ω : Outcome d) {e : Edge d} {l r : List (Edge d)}
    (he : e ∈ ω.2) (eq : schedule (normalized ω) = l ++ e :: r) :
    ∀ f ∈ l, f ∈ ω.2 := by
  have h : (schedule (normalized ω)).Pairwise
      (fun a b => b ∈ ω.2 → a ∈ ω.2) := by
    rw [schedule_normalized,front,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · apply all_pairs
      exact fun _ ha _ _ _ => of_decide_eq_true (List.mem_filter.mp ha).2
    · apply all_pairs
      intro a _ b hb h
      simp [h] at hb
    · exact fun _ ha _ _ _ => of_decide_eq_true (List.mem_filter.mp ha).2
  rw [eq,List.pairwise_append] at h
  exact fun f hf => h.2.2 _ hf e (by simp) he

end Response.Cube
