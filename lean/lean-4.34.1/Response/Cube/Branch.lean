module

public import Response.Cube.Choose
public import Response.Cube.Finished
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u : Station M X t B} {a : Chart X W (n+1) m} {q : EventSlot d}

structure Branch (a : Chart X W (n+1) m) (u : Station M X t B) (q : EventSlot d) where
  idx : Loc W m
  eq : a.event idx = q
  child : Chart X (kids q) n (d-2)
  fit : child.Fits u
  resources : child.resources = Station.below (a.slot idx)
  desc : ∀ z, Descent (a.data z) (u.a.times z) q (child.data z)

theorem Tape.branch (h : Tape a s u univ) (fit : a.Fits s) (mem : q ∈ agenda u.ρ W) :
    Nonempty (a.Branch u q) := by
  obtain ⟨j,rfl⟩ := h.lookup fit mem
  let p := a.event j
  have r := h.registered fit (mem_univ j) (event_mem.mp mem).2.2.1
  obtain ⟨f,lab⟩ := r.labels
  let y : kids p → X.Ω → (young d n).Ω := fun e z => (a.slot j z (f e)).2
  have ch : ∃ L : Chart X (kids p) n (d-2), L.Fits u ∧ L.rows = y := by
    apply choose y r.known r.inside
    intro e
    obtain ⟨l,hl,ep,rows⟩ := r.children e.val e.property
    let T := univ.erase e.val.val.1
    have lm : l ∈ T := mem_erase.mpr ⟨hl,mem_univ _⟩
    refine ⟨T.erase l,?_,?_,?_⟩
    · rw [card_erase_of_mem lm]
      simp [T,card_erase_of_mem]; omega
    · exact fun k hk => rows k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
    intro k hk no
    have eq : k = l := by
      by_contra ne
      exact no (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨hk,mem_univ _⟩⟩)
    subst k
    have owner : p.1 ∈ u.K := h.after.sub (fit.known j.1.property)
    have ne : p.1 ≠ e.val := by
      intro same
      have bad : p.1 ∈ kids p := same.symm ▸ e.property
      exact misses_self (a.proper j.1 j.2) bad
    have inFace : p.1 ∈ face e.val l := by
      rw [ep,face_eq]
      exact mem_insert_self _ _
    rw [face_eq] at inFace
    exact ⟨p.1,(mem_insert.mp inFace).resolve_left ne,owner,(event_mem.mp mem).2.2.2 _ e.property⟩
  obtain ⟨L,g,ey⟩ := ch
  refine ⟨⟨j,rfl,L,g,?_,?_⟩⟩
  · unfold resources Station.below Bundle.children
    rw [ey,Station.list_sum]
    exact Fintype.sum_equiv f _ _ (fun _ => rfl)
  · intro z
    refine ⟨j.1.property,j.2,f,rfl,a.inj j.1,lab z,?_⟩
    intro e
    unfold data
    rw [ey]
    rfl

end Response.Cube.Chart
