module

public import Response.Cube.Independence
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u : Station M X t B} {a : Chart X W (n+1) m}
    {q : EventSlot d}

theorem Tape.complete (h : Tape a s u univ) (fit : a.Fits s) :
    ∀ e ∈ W, Complete u.ρ u.C e := by
  intro e he k hk
  let b : W := ⟨e,he⟩
  by_cases found : ∃ i, a.dir b i = k
  · obtain ⟨i,rfl⟩ := found
    rcases h.status fit (mem_univ (b,i)) with r|r
    · exact .inr (.inl r.1)
    · exact .inl r.known
  push Not at found
  obtain ⟨f,hf,fk,lt⟩ := fit.excluded b k hk found
  exact .inr (.inr ⟨f,hf,h.after.sub fk,(h.after.lt (fit.known he) fk).mpr lt⟩)

theorem Tape.ready (h : Tape a s u univ) (fit : a.Fits s) (z : X.Ω) (hz : z ∈ u.ideal) :
    ∀ e, (a.data z e).ready u.ρ (u.a.times z) e.val t := by
  intro e
  constructor
  · intro i
    refine ⟨a.proper e i,?_⟩
    rcases h.status fit (mem_univ (e,i)) with r|r
    · exact .inl ⟨r.unknown,r.2 z hz⟩
    · obtain ⟨f,lab⟩ := r.labels
      exact .inr ⟨r.known,f,lab z⟩
  · intro k hk can
    by_contra! no
    obtain ⟨f,hf,fk,lt⟩ := fit.excluded e k hk no
    exact (not_lt.mpr ((h.after.lt (fit.known e.property) fk).mpr lt).le) (can.2 _ hf)

theorem Tape.lookup (h : Tape a s u univ) (fit : a.Fits s) (mem : q ∈ agenda u.ρ W) :
    ∃ j, a.event j = q := by
  obtain ⟨z,hz⟩ := u.witness
  obtain ⟨he,hk,can⟩ := event_mem.mp mem
  let e : W := ⟨q.1,he⟩
  obtain ⟨i,eq⟩ := (h.ready fit z hz e).2 _ hk can
  exact ⟨(e,i),Prod.ext rfl eq⟩

theorem Tape.disjoint (h : Tape a s u univ) (fit : a.Fits s)
    (i : EventSlot d) (hi : i ∈ agenda u.ρ W)
    (j : EventSlot d) (hj : j ∈ agenda u.ρ W) (ne : i ≠ j) :
    Disjoint (kids i) (kids j) := by
  obtain ⟨l,rfl⟩ := h.lookup fit hi
  obtain ⟨r,rfl⟩ := h.lookup fit hj
  exact h.separate fit l r (mem_univ _) (mem_univ _)
    (fun eq => ne (congrArg a.event eq)) (event_mem.mp hi).2.2.1 (event_mem.mp hj).2.2.1

end Response.Cube.Chart
