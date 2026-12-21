module

public import Response.Cube.Mode
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

structure Station {d : ℕ} (M : Mode d) (X : Space) (t : ℝ) (B : ℕ) where
  K : Finset (Edge d)
  ρ : Ranking K
  C : Finset (Finset (Edge d))
  valid : M.frame K ρ C
  base : M.base ⊆ K
  known : M.group ⊆ K
  bound : K.card ≤ M.base.card+B
  Y : Space
  a : Layout X Y K
  D : Cell X
  state : D.set = a.condition (bin t ρ)

namespace Station
variable {d B : ℕ} {M : Mode d} {X : Space} {t : ℝ}
    {s u v : Station M X t B} {z : X.Ω} {e f : Edge d}

abbrev real (s : Station M X t B) := transcript s.K s.ρ s.C
abbrev ideal (s : Station M X t B) := s.D.set
abbrev pending (s : Station M X t B) (q : EventSlot d) := Pending M.inside s.K s.C q.1 q.2
abbrev haveList (s : Station M X t B) (l : List (Bundle X)) := Bundle.Available s.a (Bundle.pack l)
abbrev run (s : Station M X t B) (E : Ideal.Experiment X) (S : Sampling d) (c : ℝ) :=
  Runs E S (M.goal S t B) s.D s.real c

structure After (s u : Station M X t B) : Prop where
  sub : s.K ⊆ u.K
  real : ∀ ω, u.real ω → s.real ω
  ideal : u.ideal ⊆ s.ideal
  times : ∀ z, restrict sub (u.a.times z) = s.a.times z

theorem ord (h : z ∈ s.ideal) : s.a.times z ∈ bin t s.ρ := by
  unfold ideal at h
  rw [s.state] at h
  exact h.1

theorem feasible (s : Station M X t B) : negative s.C s.K := (M.facts s.valid).1

theorem sample (s : Station M X t B) : ∃ ω, s.real ω := by
  obtain ⟨σ,eq,_⟩ := rank_unique 1 s.K s.ρ
  exact ⟨(liftPerm s.K σ * 1,s.K),⟨Subset.rfl,s.feasible⟩,eq⟩

theorem witness (s : Station M X t B) : ∃ z, z ∈ s.ideal := by
  by_contra! h
  have e : s.D.set = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  have p := s.D.pos
  simp [e] at p

namespace After
theorem refl (s : Station M X t B) : After s s :=
  ⟨Subset.rfl,fun _ h => h,Set.Subset.rfl,fun _ => rfl⟩

theorem trans (h : After s u) (g : After u v) : After s v :=
  ⟨h.sub.trans g.sub,fun _ a => h.real _ (g.real _ a),g.ideal.trans h.ideal,
    fun z => (congrArg (restrict h.sub) (g.times z)).trans (h.times z)⟩

theorem eq (h : After s u) (z : X.Ω) (he : e ∈ s.K) :
    value (u.a.times z) e = value (s.a.times z) e := old_value h.sub (h.times z) he

theorem lt (h : After s u) (he : e ∈ s.K) (hf : f ∈ s.K) :
    place u.ρ e < place u.ρ f ↔ place s.ρ e < place s.ρ f := by
  obtain ⟨z,hz⟩ := u.witness
  rw [← Clock.compare (ord hz).2 (h.sub hf) (h.sub he),
    ← Clock.compare (ord (h.ideal hz)).2 hf he,h.eq z he,h.eq z hf]

end After
end Station
end Response.Cube
