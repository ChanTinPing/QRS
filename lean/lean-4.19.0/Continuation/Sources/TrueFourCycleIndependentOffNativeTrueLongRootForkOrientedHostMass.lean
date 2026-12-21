module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalCleanCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offLongRootLiveDirections (N : ℕ) (G : Graph) : Finset (ℕ×ℕ) :=
  ((range N).product (range N)).filter (fun u=>edge u.1 u.2∈G.toFinset)

theorem off_long_root_live_directions_card
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N)) :
    (offLongRootLiveDirections N G).card≤2*G.toFinset.card := by
  let R := offLongRootLiveDirections N G
  let T := G.toFinset.product (univ : Finset Bool)
  let f (u : ℕ×ℕ) := (edge u.1 u.2, decide (u.1≤u.2))
  have hRt : R.card≤T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      exact mem_product.mpr ⟨(mem_filter.mp hu).2,mem_univ _⟩
    · intro u hu v hv h
      have hE : edge u.1 u.2=edge v.1 v.2 := congrArg Prod.fst h
      have hB : decide (u.1≤u.2)=decide (v.1≤v.2) := congrArg Prod.snd h
      rcases edge_eq_iff.mp hE with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Prod.ext h₁ h₂
      · have hNe : u.1≠u.2 := by
          intro he
          have hOrder := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp (mem_filter.mp hu).2))).1
          simp [he,edge] at hOrder
        rw [←h₁,←h₂] at hB
        rcases lt_or_gt_of_ne hNe with hlt|hgt
        · simp [hlt.le,not_le_of_gt hlt] at hB
        · simp [hgt.le,not_le_of_gt hgt] at hB
  simpa [R,T,Finset.card_product,mul_comm] using hRt

theorem off_long_root_oriented_fibre_needs_live
    (N l r : ℕ) (G : Graph) (q : OffLongRootWheel N l r) (x s : ℕ)
    (hq : q∈offLongRootOrientedFibre N l r G x s) : edge x s∈G.toFinset := by
  obtain ⟨U,_,_,hStar,_⟩ := off_long_root_physical_wheel_reads_closed N l r G x s q hq
  exact hStar (mem_image_of_mem _ (List.mem_toFinset.mpr List.mem_cons_self))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
