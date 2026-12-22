module

public import TrueFourCycleNativeLateActualMatchedChart
public import TrueFourCycleNativeLateTetraExteriorPrice
@[expose] public section

/-! The exterior chart requires no free choice of a physical
triangle after decoding. Its remaining fixed auxiliary alphabet
is one of six seed resources, one of 21 optional marked indices,
and one bit only for the two zero-prefix lengths. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def tetraExteriorAlphabet := Fin 6 × Fin 21 × Bool

instance : Fintype tetraExteriorAlphabet := inferInstanceAs (Fintype (Fin 6 × Fin 21 × Bool))

theorem tetraExteriorAlphabet_card : Fintype.card tetraExteriorAlphabet=252 := by
  change Fintype.card (Fin 6 × Fin 21 × Bool)=252
  simp

def tetraSeedIndex (seed : Finset Edge) (size : seed.card=6) (i : Fin 6) : ↑seed :=
  ((Fintype.equivFin ↑seed).trans (finCongr (by simpa only [Fintype.card_coe] using size))).symm i

def optionalTetraMark (M : Finset Edge) (i : Fin 21) : Option Edge := by
  classical
  let E := Fintype.equivFin ↑M
  if hi : 0 < i.val ∧ i.val-1<M.card then
    exact some ((E.symm ⟨i.val-1,by simpa only [Fintype.card_coe] using hi.2⟩).val)
  else
    exact none

theorem optional_tetra_mark_never_outside_roster
    (M : Finset Edge) (i : Fin 21) :
    (optionalTetraMark M i).toList.toFinset⊆M := by
  classical
  unfold optionalTetraMark
  split
  · intro j hj
    exact (by simpa only [Option.toList_some,List.toFinset_cons,List.toFinset_nil,
      Finset.insert_empty,Finset.mem_singleton] using hj : j=_).symm ▸ Subtype.property _
  · simp

theorem optional_tetra_mark_surjective_on_roster
    (M : Finset Edge) (hM : M.card≤20) (z : Option Edge) (hz : z.toList.toFinset⊆M) :
    ∃ i,optionalTetraMark M i=z := by
  classical
  cases z with
  | none => exact ⟨0,by simp [optionalTetraMark]⟩
  | some e =>
    have hE : e∈M := hz (by simp)
    let a : ↑M := ⟨e,hE⟩
    let E := Fintype.equivFin ↑M
    let k := E a
    have hk : k.val<M.card := by simpa only [Fintype.card_coe] using k.isLt
    refine ⟨⟨k.val+1,by omega⟩,?_⟩
    unfold optionalTetraMark
    have hP : 0<k.val+1 ∧ k.val+1-1<M.card := by omega
    rw [dite_eq_left hP]
    have hV : (⟨k.val+1-1,by simpa only [Nat.add_sub_cancel,Fintype.card_coe] using hk⟩ :
        Fin (Fintype.card ↑M))=k := Fin.ext (by simp)
    rw [hV,Equiv.symm_apply_apply]

def tetraExteriorReadLength (oldWordLength : ℕ) (zeroPrefixLong : Bool) : ℕ :=
  if oldWordLength=0 then zeroPrefixLong.toNat else oldWordLength+1

theorem fixed_outer_alphabet_recovers_actual_seam
    (seed : Finset Edge) (hSix : seed.card=6) (M : Finset Edge) (hM : M.card≤20)
    (e : Edge) (he : e∈seed) (z : Option Edge) (hz : z.toList.toFinset⊆M)
    (l w : ℕ) (hl : l≤w) :
    ∃ j : tetraExteriorAlphabet,(tetraSeedIndex seed hSix j.1).val=e ∧
      optionalTetraMark M j.2.1=z ∧ tetraExteriorReadLength (min (l-1) w) j.2.2=l := by
  classical
  let e₀ : ↑seed := ⟨e,he⟩
  let i := (Fintype.equivFin ↑seed).trans (finCongr (by simpa only [Fintype.card_coe] using hSix)) e₀
  obtain ⟨k,hk⟩ := optional_tetra_mark_surjective_on_roster M hM z hz
  refine ⟨(i,k,decide (l=1)),?_,hk,?_⟩
  · change ((tetraSeedIndex seed hSix) i).val=e
    unfold tetraSeedIndex i
    rw [Equiv.symm_apply_apply]
  · have hL : l-1≤w := by omega
    rw [min_eq_left hL]
    rcases Nat.lt_or_ge l 2 with h|h
    · have h01 : l=0∨l=1 := by omega
      rcases h01 with rfl|rfl <;> rfl
    · have hN : l-1≠0 := by omega
      simp [tetraExteriorReadLength,hN]
      omega

end
end JSP960.TrueFourCycle
