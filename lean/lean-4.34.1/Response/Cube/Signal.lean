module

public import Response.Cube.Agenda
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d n : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {j : Fin d} {e : Edge d} {x : K → ℝ} {t : ℝ}

theorem value_inj (ord : x ∈ orderedBy ρ) {e f : Edge d}
    (he : e ∈ K) (hf : f ∈ K) (eq : value x e = value x f) : e = f := by
  rw [agrees _ he,agrees _ hf] at eq
  have h : ρ (ρ.symm ⟨e,he⟩) = ρ (ρ.symm ⟨f,hf⟩) := by
    apply congrArg ρ
    apply StrictMono.injective ord
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq
  simpa using congrArg Subtype.val h

theorem arrival_iff (d n : ℕ) {t u : ℝ} (ht : u ≤ t) (y : (subtree d n).X.Ω) :
    y ∈ (subtree d n).atTime u ↔
      arrival d n y ≤ u ∧ y ∈ (subtree d n).atTime t := by
  cases n
  · change (y.1 ≤ u ∧ y ∈ boundaryEvent d) ↔ _
    exact ⟨fun h => ⟨h.1,h.1.trans ht,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · exact ⟨fun h => ⟨h.1,h.1.trans ht,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- The information actually retained for a proposal. Failure
reveals a single bit. Success identifies all three clock labels. -/
def Logged (x : K → ℝ) (e : Edge d) (j : Fin d) (t : ℝ)
    (y : (iid 3 (subtree d n).X).Ω) :=
  (¬ others e j ⊆ K ∧ y ∉ triple d n t) ∨
    (others e j ⊆ K ∧ ∃ f : others e j ≃ Fin 3,
      ∀ i, value x i.val = arrival d n (y (f i)))

def allThree (d n : ℕ) (y : (iid 3 (subtree d n).X).Ω) (u : ℝ) :=
  ∀ i, y i ∈ (subtree d n).atTime u

theorem signal (ord : x ∈ bin t ρ) (he : e ∈ K) (ne : j ≠ e.val.1)
    {y : (iid 3 (subtree d n).X).Ω} (logged : Logged (n:=n) x e j t y) (s : ℝ) :
    allThree d n y (min (value x e) s) ↔
      candidate ρ e j ∧ value x (lastKid ρ (e,j)) ≤ s ∧ allThree d n y t := by
  have active : value x e ≤ t := by rw [agrees _ he]; exact active_iff.mp ord.1 _
  have l := (min_le_left (value x e) s).trans active
  unfold allThree
  simp only [arrival_iff d n l,le_min_iff]
  rcases logged with ⟨no,off⟩|⟨known,f,eq⟩
  · exact ⟨fun h => False.elim (off (fun i _ => (h i).1.1.trans active)),
      fun h => False.elim (no h.1.1)⟩
  have last := last_mem ρ (e,j)
  constructor
  · intro h
    refine ⟨⟨known,?_⟩,?_,fun i => (h i).2⟩
    · intro g hg
      apply (compare ord.2 he (known hg)).mp
      have b : value x g ≤ value x e := (eq ⟨g,hg⟩).le.trans (h _).1.1
      exact lt_of_le_of_ne b (fun v => misses_self ne (value_inj ord.2 (known hg) he v ▸ hg))
    · exact (eq ⟨_,last⟩).le.trans (h _).1.2
  · rintro ⟨can,u,yes⟩ b
    obtain ⟨g,rfl⟩ := f.surjective b
    have hh : (e,j) ∈ agenda ρ K := event_mem.mpr ⟨he,ne,can⟩
    rw [← eq]
    exact ⟨⟨((compare ord.2 he (known g.property)).mpr (can.2 _ g.property)).le,
      ((child_time ord.2 hh Finset.Subset.rfl).1 g.val g.property).trans u⟩,yes _⟩

end Response.Cube.Ideal.Clock
