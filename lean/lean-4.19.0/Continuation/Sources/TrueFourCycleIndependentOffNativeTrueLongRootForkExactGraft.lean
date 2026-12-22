module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkChartGraft
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_clean_arm_graft_unique (x s : ℕ) (L : List ℕ) (V W : DegreeGateWord)
    (hV : OffShortAliasRimTrace x s L V) (hW : OffShortAliasRimTrace x s L W) : V=W := by
  induction L generalizing s V W with
  | nil =>
    cases V <;> cases W <;> simp [OffShortAliasRimTrace] at hV hW ⊢
  | cons y L ih =>
    cases V with
    | nil => simp [OffShortAliasRimTrace] at hV
    | cons v V =>
      cases W with
      | nil => simp [OffShortAliasRimTrace] at hW
      | cons w W =>
        obtain ⟨hV₁,hV₂,_,hV'⟩ := hV
        obtain ⟨hW₁,hW₂,_,hW'⟩ := hW
        have hHead : v=w := Prod.ext (offer_eq_of_verts_eq (hV₁.trans hW₁.symm)) (hV₂.trans hW₂.symm)
        rw [hHead,ih y V W hV' hW']

/-- One clean live closed-link layout is exactly one item in the
original long native root roster, not only a dominated wheel.
The initial orientation is the given apex and other root vertex. -/
theorem off_native_true_long_root_exact_clean_graft
    (N d L : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (x s y z : ℕ) (A B : List ℕ)
    (hND : (x::s::A++B).Nodup) (hMin : 2≤A.length+B.length)
    (hLong : L<A.length ∨ L<B.length)
    (hy : (s::A).getLast?=some y) (hz : (s::B).getLast?=some z) (hyz : y≠z)
    (hStars : (s::A++B).toFinset.image (edge x)⊆G.toFinset)
    (hRim : offShortAliasRimPathEdges (offShortRootForkRim s A B)⊆G.toFinset)
    (hSeam : edge y z∈G.toFinset)
    (hLd : A.length<d) (hRd : B.length<d) :
    ∃! r : DegreeGateHostMarkedObject,
      r∈offNativeTrueLongRootForkRoster N d L A.length B.length G base ∧
      r.1=edge x s ∧
      OffShortAliasRimTrace x s A r.2.1.1 ∧ OffShortAliasRimTrace x s B r.2.1.2 ∧
      faceVerts r.2.2={x,y,z} := by
  obtain ⟨V,W,τ,hV,hW,hτ,hNest,hRaw⟩ := off_native_true_root_clean_walk_raw_graft N d G hG x s y z A B
    (List.nodup_cons.mp hND).2 (List.nodup_cons.mp hND).1 hMin hy hz hyz hStars hRim hSeam hLd hRd
  have hClean := off_native_true_root_raw_graft_is_clean N d A.length B.length G base
    (edge x s,(V,W),τ) hRaw x s A B rfl hV hW hND hNest
  refine ⟨(edge x s,(V,W),τ),⟨by simpa only [offNativeTrueLongRootForkRoster,ite_eq_left hLong] using hClean,
    rfl,hV,hW,hτ⟩,?_⟩
  intro r h
  obtain ⟨_,he,hVR,hWR,hMark⟩ := h
  exact Prod.ext he (Prod.ext (Prod.ext (off_native_clean_arm_graft_unique x s A _ V hVR hV)
    (off_native_clean_arm_graft_unique x s B _ W hWR hW)) (offer_eq_of_verts_eq (hMark.trans hτ.symm)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
