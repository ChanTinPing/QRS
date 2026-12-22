module

public import TrueFourCycleLongInjectiveFrameCoordinates
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual per-frame relative price. Uniform *physical* link estimates
are the only quantitative input; the exact frame witness and its
typed finite support are produced here. -/
theorem longInjective_actual_frame_price
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D)
    (d a b : ℕ) (hLong : 2≤a+b) (ha : a+1<d) (hb : b+1<d)
    (hS : ∀ f∈G.toFinset,f.1<f.2) (hN : ∀ f∈G.toFinset,f.2<N)
    (h Deg : ℝ) (hh : 0<h) (hDeg : 0<Deg)
    (q : ℕ) (hq : 2*q≤a+b+1)
    (A B ξ : ℝ) (hA : 0≤A) (hB : 0≤B) (hξ : 0≤ξ)
    (hShort : ∀ u : GraphVertex G,∀ r>0,r≤a+b+1→∀ s t,((effectivePhysicalLink G u h)^r) s t≤A)
    (hLongMix : ∀ u : GraphVertex G,∀ r≥q,r≤a+b+1→∀ s t,((effectivePhysicalLink G u h)^r) s t≤B)
    (hMix : ∀ u : GraphVertex G,∀ s t,|((effectivePhysicalLink G u h)^(a+b+1)) s t-1/Deg|≤ξ/Deg) :
    ∃ fin : Fintype {P : List ℕ×List ℕ // F.Paths a b P},
      |(@Fintype.card _ fin:ℝ)-h^(a+b+1)/Deg|≤
        (ξ+(((a+b:ℕ):ℝ)^2+((a+b:ℕ):ℝ)*(k+3:ℕ))*(A*B)*Deg)*(h^(a+b+1)/Deg) := by
  obtain ⟨u,x,z,hu,hx,hz⟩ := longInjective_frame_actual_coordinates F hS
  let E := (longInjective_fixed_frame_equiv F d a b hLong ha hb).trans
    (longInjective_native_clean_matrix_equiv F d a b h hh hLong ha hb hS hN u hu x z hx hz)
  let fin : Fintype {P : List ℕ×List ℕ // F.Paths a b P} := Fintype.ofEquiv _ E.symm
  let := fin
  refine ⟨fin,?_⟩
  rw [Fintype.card_congr E]
  have H := longInjective_physical_clean_count_relative G u hS h Deg hh hDeg (a+b) q hq x z F.old
    A B ξ hA hB hξ (hShort u) (hLongMix u) (hMix u)
  refine H.trans ?_
  have hOld : (F.old.card:ℝ)≤(k+3:ℕ) := by exact_mod_cast longInjective_frame_old_size F
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hOld (by positivity)) _)
      (mul_nonneg hA hB)) hDeg.le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
