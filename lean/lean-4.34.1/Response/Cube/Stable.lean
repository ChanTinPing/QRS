module

public import Response.Cube.Branch
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B k : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u : Station M X t B} {a : Chart X W n m}

namespace Station.After

theorem merge (h : s.After u) (known : W ⊆ s.K) (L : W → RowData d n m) (z : X.Ω) :
    mergeClear L (u.a.times z) t ↔ mergeClear L (s.a.times z) t := by
  unfold mergeClear
  apply forall_congr'
  intro e
  rw [h.eq z (known e.property)]

theorem reach (h : s.After u) (known : W ⊆ s.K) (L : W → RowData d n m) (z : X.Ω)
    (e : W) (r : Route d n m k) :
    Reach (u.a.times z) L e r ↔ Reach (s.a.times z) L e r := by
  constructor
  · intro v
    refine ⟨?_,?_,?_⟩
    · rw [← h.eq z (known e.property)]; exact v.visit
    · rw [← h.eq z (known e.property)]; exact v.before
    · intro f ne
      rw [← h.eq z (known f.property)]; exact v.siblings f ne
  · intro v
    refine ⟨?_,?_,?_⟩
    · rw [h.eq z (known e.property)]; exact v.visit
    · rw [h.eq z (known e.property)]; exact v.before
    · intro f ne
      rw [h.eq z (known f.property)]; exact v.siblings f ne

theorem balance (h : s.After u) (known : W ⊆ s.K) (L : W → RowData d n m) (z : X.Ω)
    (hd : 4 ≤ d) (hm : d-2 ≤ m) :
    fuel hd hm (u.a.times z) L t = fuel hd hm (s.a.times z) L t := by
  simp only [fuel,Clock.layer,fee,h.reach known L z]

end Station.After

namespace Chart

structure Clean (a : Chart X W n m) (s : Station M X t B) (z : X.Ω) : Prop where
  pos : ∀ e : W, 0 < value (s.a.times z) e.val
  reg : ∀ e, goodRows d n m (a.data z e).slots

theorem Clean.extend {z : X.Ω} (h : a.Clean s z) (after : s.After u) (known : W ⊆ s.K) :
    a.Clean u z :=
  ⟨fun e => (h.pos e).trans_eq (after.eq z (known e.property)).symm,h.reg⟩

theorem Branch.clean {q : EventSlot d} {a : Chart X W (n+1) m} {z : X.Ω}
    (b : a.Branch s q) (h : a.Clean s z) : b.child.Clean s z := by
  let g := b.desc z
  let o : W := ⟨q.1,g.owner⟩
  have good (e : kids q) := h.reg o g.idx (g.label e)
  constructor
  · intro e
    rw [g.clock]; exact (good e).1
  · intro e
    rw [g.rows]; exact (good e).2

theorem Fits.extend (h : a.Fits s) (after : s.After u)
    (keep : ∀ j, u.pending (a.event j)) : a.Fits u := by
  refine ⟨h.known.trans after.sub,h.inside,keep,?_⟩
  intro e k hk no
  obtain ⟨f,hf,fk,lt⟩ := h.excluded e k hk no
  exact ⟨f,hf,after.sub fk,(after.lt (h.known e.property) fk).mpr lt⟩

end Chart
end Response.Cube
