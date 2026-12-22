module

public import CriticalQueryTrueResidualForestChordWitnessSlots
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Each finite pattern is encoded by a map on the fixed slot type.
The image of that map chooses one slot for each physical cut piece. -/
theorem forest_chord_representative_map (g : I→V) :
    ∃ r : I→I,
      (∀ i,g (r i)=g i) ∧
      ((univ : Finset I).image r).card=((univ : Finset I).image g).card := by
  classical
  by_cases hn : Nonempty I
  · let : Nonempty I := hn
    let r := fun i=>Function.invFun g (g i)
    have hR (i : I) : g (r i)=g i := Function.invFun_eq ⟨i,rfl⟩
    refine ⟨r,hR,?_⟩
    have hImg : ((univ : Finset I).image r).image g=(univ : Finset I).image g := by
      rw [image_image]
      exact image_congr (fun i _=>hR i)
    rw [←hImg]
    symm
    apply card_image_of_injOn
    intro i hi j hj he
    obtain ⟨i',_,rfl⟩:=mem_image.mp hi
    obtain ⟨j',_,rfl⟩:=mem_image.mp hj
    rw [hR i',hR j'] at he
    exact congrArg (Function.invFun g) he
  · let : IsEmpty I := not_nonempty_iff.mp hn
    exact ⟨id,fun i=>isEmptyElim i,by simp⟩

theorem forest_chord_witness_family_pattern_card {W V : Type*} [DecidableEq W] [Fintype V]
    [DecidableEq V] (A : V→Finset V) (L B : ℕ)
    (hBall : ∀ v,(forestStepBall A v L).card≤B)
    (S : Finset W) (code : W→I→V) (r : I→I)
    (hInj : Set.InjOn code (↑S : Set W))
    (hTest : ∀ w∈S,∀ i,code w i∈forestStepBall A (code w (r i)) L) :
    S.card≤Fintype.card V^((univ : Finset I).image r).card*
      B^(Fintype.card I-((univ : Finset I).image r).card) := by
  classical
  let K := (univ : Finset I).image r
  have hRep (j : I) (_ : j∉K) : r j∈K := mem_image_of_mem r (mem_univ j)
  have hEnd := forest_count_piece_representatives (I:=I) (V:=V) A L B hBall K r hRep
  refine le_trans ?_ hEnd
  apply card_le_card_of_injOn code _ hInj
  intro w hw
  let : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  exact mem_filter.mpr ⟨mem_univ _,fun j _=>hTest w hw j⟩
end
end JSP960.CriticalQuery.FixedSample
