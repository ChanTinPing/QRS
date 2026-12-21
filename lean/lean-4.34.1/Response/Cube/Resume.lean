module

public import Response.Cube.Progress
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart.Board
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g j k : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u v w : Station M X t B} {a : Chart X W (n+1) (m+1)}
    {F : Finset (EventSlot d)} {b : Board a s u} {q : EventSlot d}


theorem finish {ans : Bool} (h : s.After u) (known : W ⊆ s.K)
    (res : ∀ z ∈ u.ideal, ∀ ω, u.real ω →
      (mergeClear (a.data z) (u.a.times z) t ↔ ans = true) ∧
      (W ⊆ terminal (normalized ω) ↔ ans = true)) : Answer a s u ans := by
  obtain ⟨z,hz⟩ := u.witness
  obtain ⟨ω,hω⟩ := u.sample
  exact ⟨fun w hw => (res z hz w hw).2,
    fun y hy => (h.merge known _ _).symm.trans (res y hy ω hω).1⟩

namespace Progress

theorem clear (p : b.Progress g v j F) (empty : F = ∅) : Answer a s v true := by
  apply finish (b.tape.after.trans p.later) b.fit.known
  intro z hz ω hw
  have uz := p.later.ideal hz
  obtain ⟨yes,ok⟩ := (p.current z hz ω hw).resolved (Station.ord uz)
    (b.fit.known.trans b.tape.after.sub) (b.tape.ready b.fit z uz)
    (b.tape.complete b.fit) (p.later.real _ hw) empty
  rw [p.later.merge (b.fit.known.trans b.tape.after.sub)]
  exact ⟨iff_of_true yes rfl,iff_of_true ok rfl⟩

theorem protect (p : b.Progress g v j F) (mem : q ∈ F)
    (tr : Travel b.hd le_rfl (b.branches q (p.sub mem)).child v w j k) :
    ∀ i, s.pending i → i.1 ∉ W → w.pending i := by
  intro i hi no
  apply tr.keep i (p.keep i hi no)
  intro inside
  obtain ⟨l,eq⟩ := b.tape.lookup b.fit (p.sub mem)
  have sub : kids (a.event l) ⊆ u.K := eq.symm ▸ (event_mem.mp (p.sub mem)).2.2.1
  have reg := b.tape.registered b.fit (mem_univ l) sub
  exact disjoint_left.mp reg.fresh (eq.symm ▸ inside) hi.known

theorem reject (p : b.Progress g v j F) (mem : q ∈ F) (first : First u F q)
    (tr : Travel b.hd le_rfl (b.branches q (p.sub mem)).child v w j k)
    (ans : Answer (b.branches q (p.sub mem)).child v w false) :
    b.Progress g w k (F.erase q) := by
  have sub := (erase_subset q F).trans p.sub
  refine ⟨p.later.trans tr.toAfter,p.rows.trans ((Nat.le_add_right _ _).trans tr.rows),
    p.protect mem tr,sub,?_,?_,p.debit mem first tr.toAfter tr.bill⟩
  · intro i hi
    obtain ⟨ne,old⟩ := mem_erase.mp hi
    have dis := b.tape.disjoint b.fit i (sub hi) q (p.sub mem) ne
    apply (p.fit i old).extend tr.toAfter
    intro l
    exact tr.keep _ ((p.fit i old).openRows l) (disjoint_left.mp dis l.1.property)
  · intro z hz ω hw
    have vz := tr.ideal hz
    apply (p.current z vz ω (tr.real ω hw)).advance
    · rw [((b.branches q (p.sub mem)).desc z).iff_clear
        (Station.ord (p.later.ideal vz)) (p.sub mem),
        ← p.later.merge (b.branches q (p.sub mem)).fit.known,ans.ideal z hz]
      decide
    · exact fun yes => Bool.false_ne_true ((ans.real ω hw).mp yes)

theorem block (p : b.Progress g v j F) (mem : q ∈ F) (first : First u F q)
    (tr : Travel b.hd le_rfl (b.branches q (p.sub mem)).child v w j k)
    (ans : Answer (b.branches q (p.sub mem)).child v w true) :
    Travel b.hd b.hm a s w g k ∧ Answer a s w false := by
  have later := p.later.trans tr.toAfter
  have all := b.tape.after.trans later
  constructor
  · refine ⟨all,p.rows.trans ((Nat.le_add_right _ _).trans tr.rows),p.protect mem tr,?_⟩
    intro z hz clean
    obtain ⟨ω,hω⟩ := w.sample
    simpa using p.debit mem first tr.toAfter tr.bill z hz clean ω hω ∅ (empty_subset _) (by simp)
  apply finish all b.fit.known
  intro z hz ω hw
  have uz := later.ideal hz
  have yes : succeeds (a.data z) t q := by
    rw [((b.branches q (p.sub mem)).desc z).iff_clear (Station.ord uz) (p.sub mem),
      ← p.later.merge (b.branches q (p.sub mem)).fit.known,ans.ideal z hz]
  obtain ⟨no,neg⟩ := (p.current z (tr.ideal hz) ω (tr.real ω hw)).blocked mem (Station.ord uz)
    (b.fit.known.trans b.tape.after.sub) (b.tape.ready b.fit z uz)
    (b.tape.complete b.fit) (later.real _ hw) yes ((ans.real ω hw).mpr rfl)
  rw [later.merge (b.fit.known.trans b.tape.after.sub)]
  exact ⟨iff_of_false no Bool.false_ne_true,iff_of_false neg Bool.false_ne_true⟩

end Progress
end Response.Cube.Chart.Board
