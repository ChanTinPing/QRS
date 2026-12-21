module

public import TrueFourCycleNonincidentFiniteUnion
public import TrueFourCycleNonincidentFullDepthBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- A single finite union, not an assertion of independence. Every
ordinary raw outcome is in one of the actual shape fibers. The two
tail cases account for the failed raw cap or excess ≥40. -/
theorem nonincident_all_native_shapes_budget
    {H : Type*} {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (Q : OutcomeLaw H) (ν : ∀ h,Measure (X h)) (hν : ∀ h,IsFiniteMeasure (ν h))
    (bad rawFail overflow : ∀ h,Set (X h))
    (cap n r : ℕ) (shape : Fin (cap+1)×Fin 81→∀ h,Set (X h))
    (M : ℕ→ℕ→ℝ) (p C θ Uraw Uover : ℝ)
    (hp : 0≤p) (hC : 0≤C) (hθ : 0≤θ) (hDensity : 1≤(n:ℝ)*p^2)
    (hCover : ∀ h∈Q.outcomes,bad h⊆rawFail h∪(overflow h∪⋃ i,shape i h))
    (hRaw : mixedClockMass Q ν rawFail≤Uraw)
    (hOver : mixedClockMass Q ν overflow≤Uover)
    (hEmpty : ∀ i : Fin (cap+1)×Fin 81,i.1.val < i.2.val → ∀ h,shape i h=∅)
    (hShape : ∀ i : Fin (cap+1)×Fin 81,i.2.val ≤ i.1.val → mixedClockMass Q ν (shape i) ≤
      M i.1.val i.2.val*p^(r+2*(i.1.val-i.2.val)+1)*
        (C^1520*θ^i.1.val/(i.1.val.factorial:ℝ)))
    (hCount : ∀ l≤cap,∀ b≤80,b≤l →
      M l b≤((1521*(cap+1)^1520:ℕ):ℝ)*(3^l*((cap+4:ℕ):ℝ)^160*(n:ℝ)^(l-b))) :
    mixedClockMass Q ν bad ≤ Uraw+Uover+
      81*((1521*(cap+1)^1520:ℕ):ℝ)*((cap+4:ℕ):ℝ)^160*
        p^(r+1)*C^1520*Real.exp (3*((n:ℝ)*p^2)*θ) := by
  classical
  let pay l b := M l b*p^(r+2*(l-b)+1)*(C^1520*θ^l/(l.factorial:ℝ))
  have hS : (∑ i,mixedClockMass Q ν (shape i))≤
      ∑ l∈Finset.range (cap+1),∑ b∈(Finset.range 81).filter (fun b=>b≤l),pay l b := by
    calc
      _ ≤ ∑ i : Fin (cap+1)×Fin 81, if i.2.val ≤ i.1.val then pay i.1.val i.2.val else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i.2.val ≤ i.1.val
        · simpa [hi,pay] using hShape i hi
        · simp [hi,mixedClockMass,hEmpty i (lt_of_not_ge hi)]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine (Fin.sum_univ_eq_sum_range (fun l : ℕ =>
          ∑ b : Fin 81, if b.val ≤ l then pay l b.val else 0) (cap+1)).trans ?_
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.sum_filter]
        exact Fin.sum_univ_eq_sum_range (fun b : ℕ => if b ≤ l then pay l b else 0) 81
  have hβ := nonincident_sparse_roster_sum_with_omissions (n:ℝ) p θ C r cap 80 1520
    hp hθ hC hDensity M hCount
  exact (nonincident_cover_mass_three_cases Q ν hν bad rawFail overflow shape hCover).trans
    (add_le_add (add_le_add hRaw hOver) (hS.trans hβ))

#print axioms nonincident_all_native_shapes_budget
end
end JSP960.TrueFourCycle
