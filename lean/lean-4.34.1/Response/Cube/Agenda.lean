module

public import Response.Cube.Decision
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Ideal.Clock

abbrev EventSlot (d : ℕ) := Edge d × Fin d
def kids {d : ℕ} (s : EventSlot d) := others s.1 s.2

variable {d : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {C : Finset (Finset (Edge d))} {ω : Outcome d} {s : EventSlot d}

def agenda (ρ : Ranking K) (W : Finset (Edge d)) : Finset (EventSlot d) :=
  univ.filter fun q => q.1 ∈ W ∧ q.2 ≠ q.1.val.1 ∧ candidate ρ q.1 q.2

theorem event_mem :
    s ∈ agenda ρ W ↔ s.1 ∈ W ∧ s.2 ≠ s.1.val.1 ∧ candidate ρ s.1 s.2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem real_group (real : transcript K ρ C ω) (known : W ⊆ K)
    (rows : ∀ e ∈ W, Complete ρ C e) :
    W ⊆ terminal (normalized ω) ↔
      ∀ q ∈ agenda ρ W, ¬kids q ⊆ terminal (normalized ω) := by
  constructor
  · intro alive q h
    obtain ⟨hq,ne,c⟩ := event_mem.mp h
    exact (real_decision real (known hq) (rows _ hq)).mp (alive hq) _ ne c
  · intro clear e he
    apply (real_decision real (known he) (rows e he)).mpr
    exact fun j ne c => clear (e,j) (event_mem.mpr ⟨he,ne,c⟩)

theorem kids_nonempty (s : EventSlot d) : (kids s).Nonempty :=
  ⟨Response.Cube.side s.1.val.2 s.2,by simp [kids,others,children]⟩

def lastKid (ρ : Ranking K) (s : EventSlot d) :=
  (exists_max_image (kids s) (place ρ) (kids_nonempty s)).choose

theorem last_mem (ρ : Ranking K) (s : EventSlot d) :
    lastKid ρ s ∈ kids s := (exists_max_image _ _ (kids_nonempty s)).choose_spec.1

def eventRank (ρ : Ranking K) (s : EventSlot d) := place ρ (lastKid ρ s)

theorem le_rank {e : Edge d} (he : e ∈ kids s) : place ρ e ≤ eventRank ρ s :=
  (exists_max_image (kids s) (place ρ) (kids_nonempty s)).choose_spec.2 _ he

theorem child_time {x : K → ℝ} (ord : x ∈ orderedBy ρ) (hs : s ∈ agenda ρ W)
    (known : W ⊆ K) : (∀ f ∈ kids s, value x f ≤ value x (lastKid ρ s)) ∧
      value x (lastKid ρ s) < value x s.1 := by
  obtain ⟨mem,_,full,less⟩ := event_mem.mp hs
  have last := last_mem ρ s
  refine ⟨?_,(compare ord (known mem) (full last)).mpr (less _ last)⟩
  exact fun f hf => not_lt.mp fun h =>
    not_lt.mpr (le_rank hf) ((compare ord (full hf) (full last)).mp h)

theorem first_event {F : Finset (EventSlot d)} (sub : F ⊆ agenda ρ W)
    (dis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (kids i) (kids j))
    (ne : F.Nonempty) :
    ∃ q ∈ F, ∀ x ∈ orderedBy ρ, ∀ j ∈ F, j ≠ q →
      value x (lastKid ρ q) < value x (lastKid ρ j) := by
  obtain ⟨q,hq,min⟩ := exists_min_image F (eventRank ρ) ne
  refine ⟨q,hq,?_⟩
  intro x hx j hj neq
  have g : ∀ z ∈ F, lastKid ρ z ∈ K :=
    fun z hz => (event_mem.mp (sub hz)).2.2.1 (last_mem _ _)
  apply (compare hx (g j hj) (g q hq)).mpr
  apply lt_of_le_of_ne (min _ hj)
  intro eq
  unfold eventRank place at eq
  rw [dite_eq_left (g q hq),dite_eq_left (g j hj)] at eq
  have e : lastKid ρ q = lastKid ρ j := congrArg Subtype.val (ρ.symm.injective (Fin.ext eq))
  exact disjoint_left.mp (dis j hj q hq neq) (last_mem ρ j) (e ▸ last_mem ρ q)

end Response.Cube.Ideal.Clock
