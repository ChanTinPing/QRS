module

public import TrueFourCycleNativeOwnedSecondaryTransport
public import TrueFourCycleNativeConeOwnedIntegral
@[expose] public section

/-! The canonical comparison order is a function of the declared
oriented core and the original root edges only. It is independent
of the priority tape and of the other vertices in the accepted
prefix. Both old ownership and the signed mass are unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m L : ℕ}

def nativeConeComparisonOrder (root : Fin 3→Edge) (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    Equiv.Perm (Fin 3) :=
  if root 1=coneSpoke v xs (Fin.last L) then Equiv.refl _ else swapSecondaryRoot

theorem native_cone_comparison_order_exact
    (root : Fin 3→Edge) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hInj : Function.Injective root) (hSeed : ∀ i,root i∈conePathSeed v xs)
    (hFirst : root 0=coneSpoke v xs 0) :
    let ρ := nativeConeComparisonOrder root v xs
    root (ρ 0)=coneSpoke v xs 0 ∧ root (ρ 1)=coneSpoke v xs (Fin.last L) ∧
      root (ρ 2)=conePathClosure xs := by
  classical
  intro ρ
  have hR (i : Fin 3) : root i=conePathClosure xs∨root i=coneSpoke v xs 0∨
      root i=coneSpoke v xs (Fin.last L) := by
    simpa only [conePathSeed,coneSpoke,Finset.mem_insert,Finset.mem_singleton] using hSeed i
  have h0 (i : Fin 3) (hi : i≠0) : root i≠coneSpoke v xs 0 :=
    fun h=>hi (hInj (h.trans hFirst.symm))
  by_cases h1 : root 1=coneSpoke v xs (Fin.last L)
  · have h2 : root 2=conePathClosure xs := by
      rcases hR 2 with hj|hj|hj
      · exact hj
      · exact (h0 2 (by decide) hj).elim
      · exact ((by decide : (2:Fin 3)≠1) (hInj (hj.trans h1.symm))).elim
    simpa only [ρ,nativeConeComparisonOrder,ite_eq_left h1,Equiv.refl_apply] using ⟨hFirst,h1,h2⟩
  · have h12 : root 1=conePathClosure xs := by
      rcases hR 1 with hj|hj|hj
      · exact hj
      · exact (h0 1 (by decide) hj).elim
      · exact (h1 hj).elim
    have h21 : root 2=coneSpoke v xs (Fin.last L) := by
      rcases hR 2 with hj|hj|hj
      · exact ((by decide : (2:Fin 3)≠1) (hInj (hj.trans h12.symm))).elim
      · exact (h0 2 (by decide) hj).elim
      · exact hj
    have hσ₀ : swapSecondaryRoot 0=0 := by decide
    have hσ₁ : swapSecondaryRoot 1=2 := by decide
    have hσ₂ : swapSecondaryRoot 2=1 := by decide
    simp only [ρ,nativeConeComparisonOrder,ite_eq_right h1,hσ₀,hσ₁,hσ₂]
    exact ⟨hFirst,h21,h12⟩

theorem native_owned_cell_compare_order_invariant
    (hi : ∀ U∈os,Eligible g U) (T : Offer) (first : Edge) (C : OwnedMarkedCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hFoc : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus)
    (root : Fin 3→Edge) (v : ℕ) (xs : Fin (L+1)↪ℕ) :
    let ρ := nativeConeComparisonOrder root v xs
    nativeOwnedCellRawScore hi T first C phys p q r t x=
      nativeOwnedCellRawScore hi T first C phys p q (r∘ρ) (t∘ρ) x := by
  intro ρ
  unfold ρ nativeConeComparisonOrder
  split
  · rfl
  · exact native_owned_cell_secondary_swap hi T first C phys p q r t x hHost hCanon hFoc

end
end JSP960.TrueFourCycle
