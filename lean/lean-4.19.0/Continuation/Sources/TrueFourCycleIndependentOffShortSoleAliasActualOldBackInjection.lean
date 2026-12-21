module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldNativeMoment
public import TrueFourCycleIndependentOffShortActualBackCardAtOriginalRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Same oriented wheel and same true pivot: inject into *one*
backwards roster across all original roots, with a single bounded
old-label slot. In particular the final column is not multiplied
by the number of roots a second time. -/
theorem off_short_old_same_wheel_pivot_card
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (k M : ℕ) (h : ℝ) (hh : 0<h) (s : OffFreshBackwardState G)
    (A : Finset DegreeGateHostMarkedObject)
    (root : A→CutEdge G) (back : A→List (OffFreshBackwardMove G T))
    (old : A→Fin M)
    (hMem : ∀ z,back z∈offShortTrueBackToRoot hw (root z) k s)
    (hInj : Function.Injective (fun z=>(root z,back z,old z))) :
    (A.card:ℝ)≤(M:ℝ)*(h^k*∑ e : CutEdge G,
      ((offShortTrueIncidenceMatrix G T hw h)^k) e s.1) := by
  let W (e : CutEdge G) := offShortTrueBackToRoot hw e k s
  let F := (Finset.univ : Finset (CutEdge G)).sigma (fun e=>(W e) ×ˢ (Finset.univ : Finset (Fin M)))
  let j (z : A) : F :=
    ⟨⟨root z,(back z,old z)⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hMem z,Finset.mem_univ _⟩⟩⟩
  have hj : Function.Injective j := by
    intro x y H
    apply hInj
    exact congrArg (fun z : F=>(z.val.1,z.val.2.1,z.val.2.2)) H
  have hC : A.card≤F.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hj
  have hEach (e : CutEdge G) :
      ((W e).card:ℝ)=h^k*((offShortTrueIncidenceMatrix G T hw h)^k) e s.1 := by
    rw [←off_short_actual_operator_as_incidence_power,
      ←off_short_true_back_to_root_card_at_original_root hw h e s k]
    change _=h^k*(h⁻¹^k*((W e).card:ℝ))
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hh.ne',one_pow,one_mul]
  calc
    _ ≤ (F.card:ℝ) := by exact_mod_cast hC
    _ = ∑ e : CutEdge G, ((W e).card:ℝ)*(M:ℝ) := by
      unfold F
      simp only [Finset.card_sigma,Finset.card_product,Finset.card_univ,Fintype.card_fin,
        Nat.cast_sum,Nat.cast_mul]
    _ = _ := by
      rw [←Finset.sum_mul]
      simp only [hEach,←Finset.mul_sum]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
