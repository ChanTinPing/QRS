module

public import TrueFourCycleIndependentOffShortSoleAliasWheelLabelReconstruction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A wheel bank is indexed by precisely these compact label arrays.
Closure and the single merged meeting point occupy no extra slot. -/
def offShortAliasWheelLabelArray (N u : ℕ) :=
  Fin (u+1) → Fin N

theorem off_short_alias_wheel_array_count (N u : ℕ)
    (F : Finset (Fin (u+1)→Fin N)) : F.card≤N^(u+1) := by
  exact (Finset.card_le_univ F).trans_eq (by simp)

/-- The original labeled vertex line has a unique compact code at
fixed arity. The finite inverse does not quotient cyclic orientation. -/
def offShortAliasListLabelCode (N u : ℕ)
    (L : List ℕ) (hL : L.length=u+1) (hN : ∀ x∈L,x<N) :
    Fin (u+1)→Fin N :=
  fun i=>⟨L.get (Fin.cast hL.symm i),
    hN _ (List.get_mem L (Fin.cast hL.symm i))⟩

theorem off_short_alias_list_label_code_injective (N u : ℕ)
    (L R : List ℕ) (hL : L.length=u+1) (hR : R.length=u+1)
    (hNL : ∀ x∈L,x<N) (hNR : ∀ x∈R,x<N)
    (hEq : offShortAliasListLabelCode N u L hL hNL=offShortAliasListLabelCode N u R hR hNR) :
    L=R := by
  apply List.ext_get (hL.trans hR.symm)
  intro i hi hj
  have hI : i<u+1 := by omega
  exact congrArg Fin.val (congrFun hEq ⟨i,hI⟩)

/-- Lift the fixed-seed stopped bound to either exact fixed width
array bank. The shape and 2u edge count are literal, so arbitrary
2-degenerate template assumptions are not needed. -/
theorem off_short_alias_true_stopped_fixed_array_bank
    (N i u : ℕ) (A : Finset (Fin (u+1)→Fin N))
    (seed : (Fin (u+1)→Fin N)→Finset Edge)
    (good : ℕ→Graph→Prop) (δ K : ℝ)
    (hδ : 0≤δ) (hK : 0<K)
    (hm : 0<lowerCommonM₀ N-3*(i:ℝ))
    (hG : ∀ j G,good j G→G.Nodup ∧
       (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(j:ℝ) ∧ G.toFinset.Nonempty ∧
       (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
         (1-δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2)≤
           ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
         ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤
           (1+δ)*(K*(lowerCommonM₀ N-3*(j:ℝ))^2)))
    (hSeed : ∀ a∈A,(seed a).card=2*u ∧ bflMomentSeedValid (range N) (seed a)) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let p := m/m₀
    let h := (N:ℝ)*p^2
    let e := 2*δ*(Real.log m₀-Real.log m)+(2*u:ℕ)/(K*m^2)+3/m
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>∑ a∈A,hostSeedIndicator (seed a) G) i 0 (physicalCompleteGraph N) ≤
      Real.exp ((2*u:ℕ)*e)*((N:ℝ)*h^u) :=
  off_short_alias_true_stopped_wheel_bank A seed N i u good δ K hδ hK hm hG
    (off_short_alias_wheel_array_count N u A) hSeed

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
