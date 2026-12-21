module

public import Response.Cube.Board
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

structure Progress (b : Board a s u) (g : ℕ) (v : Station M X t B)
    (j : ℕ) (F : Finset (EventSlot d)) : Prop where
  later : u.After v
  rows : g + W.card ≤ j
  keep : ∀ q, s.pending q → q.1 ∉ W → v.pending q
  sub : F ⊆ agenda u.ρ W
  fit : ∀ i, ∀ h : i ∈ F, (b.branches i (sub h)).child.Fits v
  current : ∀ z ∈ v.ideal, ∀ ω, v.real ω → Cursor u.ρ (a.data z) t ω F
  budget : b.reserve g v j F

def First (u : Station M X t B) (F : Finset (EventSlot d)) (q : EventSlot d) :=
  ∀ x ∈ orderedBy u.ρ, ∀ i ∈ F, i ≠ q → value x (lastKid u.ρ q) < value x (lastKid u.ρ i)

namespace Progress
theorem start (b : Board a s u) (g : ℕ) : b.Progress g u (g+W.card) (agenda u.ρ W) :=
  ⟨Station.After.refl _,le_rfl,(b.tape.movement b.hd b.hm b.upper g).keep,Subset.rfl,
   fun i hi => (b.branches i hi).fit,fun _ _ _ _ => Cursor.start _ _ _ _,b.initial g⟩

theorem travel (p : b.Progress g v j F) : Travel b.hd b.hm a s v g j := by
  refine ⟨b.tape.after.trans p.later,p.rows,p.keep,?_⟩
  intro z hz clean
  obtain ⟨ω,hω⟩ := v.sample
  simpa using p.budget z hz clean ω hω ∅ (empty_subset _) (by simp)

theorem earliest (p : b.Progress g v j F) (ne : F.Nonempty) :
    ∃ q ∈ F, First u F q :=
  first_event p.sub (fun i hi l hl => b.tape.disjoint b.fit i (p.sub hi) l (p.sub hl)) ne

theorem debit (p : b.Progress g v j F) (mem : q ∈ F) (first : First u F q)
    (after : v.After w)
    (charge : ∀ z ∈ w.ideal, (b.branches q (p.sub mem)).child.Clean v z →
      spend w k ≤ spend v j + fuel b.hd le_rfl (v.a.times z)
        ((b.branches q (p.sub mem)).child.data z) t) :
    b.reserve g w k (F.erase q) := by
  intro z hz clean ω hw U sub seen
  have vz := after.ideal hz
  have uz := p.later.ideal vz
  have old := after.real ω hw
  have en : Entered u.ρ (u.a.times z) (a.data z) t ω q :=
    ⟨F,p.current z vz ω old,mem,first _ (Station.ord uz).2⟩
  have all : insert q U ⊆ F :=
    insert_subset mem (sub.trans (erase_subset _ _))
  have no : q ∉ U := fun h => notMem_erase q F (sub h)
  have e := p.budget z vz clean ω old _ all (by simp only [forall_mem_insert]; exact ⟨en,seen⟩)
  rw [sum_insert no,credit,dite_eq_left (p.sub mem)] at e
  let l := b.branches q (p.sub mem)
  have ch := l.clean (clean.extend b.tape.after b.fit.known)
  have pay := charge z hz (ch.extend p.later l.fit.known)
  rw [p.later.balance l.fit.known] at pay
  linarith

end Progress
end Response.Cube.Chart.Board
