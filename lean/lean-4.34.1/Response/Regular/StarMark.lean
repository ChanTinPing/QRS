module

public import Response.Regular.StarRule
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

theorem gives_valid (x : Fin d → Option C) (a : Option C) :
    gives x a ↔ 1 ≤ (absent (hardSet C) x).card ∧ signal x = a := by
  constructor
  · intro g
    have h : 1 ≤ (absent (hardSet C) x).card := by
      cases a with
      | none => exact le_trans (by decide : 1 ≤ 2) g
      | some i => unfold gives at g; simp [g]
    exact ⟨h,(signal_spec x h a).mpr g⟩
  · exact fun g => (signal_spec x g.1 a).mp g.2

theorem star_mark (x : Fin (d+1) → Option C) (i : Fin (d+1)) (a : Option C) (h : gives x a) :
    signal (without x i) = if (starRule (Fin (d+1)) a).mark x i then none else a := by
  obtain ⟨v,rfl⟩ := (gives_valid x a).mp h
  generalize u : signal x = a
  cases a with
  | none =>
    split <;> by_contra f <;> exact (change_only x i v (by rw [u]; exact f)).1 u
  | some c =>
    change signal (without x i) =
      if singletonAt (alternatives (some c)) x i then none else some c
    have n := missing_centre x c u i
    by_cases e : signal (without x i) = some c
    · have m : absent (hardSet C) (without x i) = {some c} :=
        (signal_spec _ (valid_without x i v) _).mp e
      have j : singletonAt (alternatives (some c)) x i = false := by
        apply Bool.eq_false_iff.mpr
        intro y
        obtain ⟨l,s⟩ := of_decide_eq_true y
        have g : x i ∈ absent (hardSet C) (without x i) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase l,?_⟩
          intro r
          obtain ⟨b,_,b'⟩ := Finset.mem_image.mp r
          have k : i.succAbove b ∈ colourSlots x (x i) := by
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b'⟩
          rw [s] at k
          exact Fin.succAbove_ne i b (Finset.mem_singleton.mp k)
        rw [m] at g
        exact n (Finset.mem_singleton.mp g)
      simp [e,j]
    · obtain ⟨_,o,j,s⟩ := change_only x i v (by rw [u]; exact e)
      have f : singletonAt (alternatives (some c)) x i = true := by
        refine decide_eq_true ⟨Finset.mem_erase.mpr ⟨n,?_⟩,?_⟩
        · cases g : x i with
          | none => exact (j g).elim
          | some b => simp [hardSet]
        · ext b
          simp only [colourSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
          exact ⟨s b,fun h => by rw [h]⟩
      simp [o,f]

end Response.Regular
