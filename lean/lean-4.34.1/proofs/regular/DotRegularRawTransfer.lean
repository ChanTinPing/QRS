module

public import DotRegularRawCore
@[expose] public section

open Finset Equiv SimpleGraph
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter
attribute [local irreducible] Finset.univ

set_option maxHeartbeats 350000 in
theorem actualBadMass_as_raw {d n k : ℕ} (τ : RawPair (socket n d)) :
    actualBadMass k τ.val = rawBadProbability (n:=n) (d:=d) k := by
  let E := BadSimple (n:=n) (d:=d) k
  rw [actualBadMass_as_config]
  calc
    _ = (∑ σ : Perm (socket n d), if E (inPermutation τ σ) then (1:ℝ) else 0) /
        (Fintype.card (Perm (socket n d)):ℝ) := by
      apply congrArg (fun x : ℝ => x / (Fintype.card (Perm (socket n d)) : ℝ))
      apply sum_congr rfl
      intro σ _
      let hP : Prop := ∃ G : SimpleGraph (Fin n), realizes G (mate τ.val σ) ∧ ¬ G.Colorable k
      by_cases ho : hP
      · exact (ite_eq_left ho).trans (ite_eq_left (show E (inPermutation τ σ) from ho)).symm
      · exact (ite_eq_right ho).trans (ite_eq_right (show ¬E (inPermutation τ σ) from ho)).symm
    _ = _ := permutation_law_on_pairings τ E

#print axioms actualBadMass_as_raw
end Response.Regular.DotOuter
