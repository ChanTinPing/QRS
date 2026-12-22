module

public import TrueFourCycleIndependentOffShortReleaseExponents
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Each actual local port has exactly one pivot in this host.
Thus the row-summed polynomial is controlled by the native local
marked count, not by a factor equal to the number of pivots. -/
theorem off_short_actual_clean_port_count_over_pivots (N d a b : ℕ) (G : Graph) :
    (∑ f : CutEdge G,(offShortCleanPortsAtPivot N d a b G f).card) =
      (offShortCleanLocalPorts N d a b G).card := by
  let A := offShortCleanLocalPorts N d a b G
  change (∑ f : CutEdge G,(A.filter (fun p=>p.1=f.val)).card)=A.card
  have hCount (f : CutEdge G) : (A.filter (fun p=>p.1=f.val)).card =
      ∑ p∈A, if p.1=f.val then (1:ℕ) else 0 := by
    rw [←Finset.sum_filter]
    simp
  simp_rw [hCount]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p∈A,(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hn := (Finset.mem_filter.mp hp).1
      let f := offShortActualLocalPivot N d a b G ⟨p,hn⟩
      have hf : f.val=p.1 := rfl
      rw [Finset.sum_eq_single f]
      · simp [hf]
      · intro g _ hg
        refine ite_eq_right (fun he=>hg (Subtype.ext (he.symm.trans hf.symm)))
      · intro h
        exact (h (Finset.mem_univ _)).elim
    _ = _ := by simp

/-- Exact L¹ of the local polynomial coefficient at a fixed m.
This is the local count appearing in the actual transport cost. -/
theorem off_short_actual_local_field_L1 (N d L m : ℕ) (G : Graph)
    (h : ℝ) (hh : 0<h) :
    (∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|) =
      h⁻¹^(m+1) * ∑ a∈(range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L),
        ((m.choose a:ℕ):ℝ)/(m.factorial:ℝ) *
          ((offShortCleanLocalPorts N d a (m-a) G).card:ℝ) := by
  have hF (f : CutEdge G) : 0≤offShortActualLocalField N d L G h m f := by
    unfold offShortActualLocalField
    positivity
  simp only [abs_of_nonneg (hF _)]
  simp only [offShortActualLocalField,←Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.mul_sum,←Nat.cast_sum,off_short_actual_clean_port_count_over_pivots]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
