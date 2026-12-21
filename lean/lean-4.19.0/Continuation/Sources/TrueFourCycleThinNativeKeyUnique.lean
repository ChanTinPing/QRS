module

public import TrueFourCycleThinPhysicalCarrier
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_thin_fixed_anchor_edge_injective (x : ℕ) :
    Function.Injective (edge x) := by
  intro u v h
  rcases edge_eq_iff.mp h with ⟨_,h⟩|⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

/-- A physical link step determines its retained anchor from its
two distinct resource edges. No arbitrary orientation survives
this readback. -/
theorem off_thin_anchor_of_first_step
    (x x' s s' y y' : ℕ) (hStart : edge x s=edge x' s') (hNext : edge x y=edge x' y')
    (hStep : s≠y) : x=x' := by
  rcases edge_eq_iff.mp hStart with ⟨h,_⟩|⟨_,hs⟩
  · exact h
  rcases edge_eq_iff.mp hNext with ⟨h,_⟩|⟨_,hy⟩
  · exact h
  · exact (hStep (hs.trans hy.symm)).elim

/-- At fixed start and anchor, the actual word reads its reached
labels in their original order. -/
theorem off_thin_trace_reached_injective
    (x s : ℕ) (L R : List ℕ) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s L W) (h' : OffShortAliasRimTrace x s R W) :
    L=R := by
  induction W generalizing s L R with
  | nil => cases L <;> cases R <;> simp_all [OffShortAliasRimTrace]
  | cons step W ih =>
    rcases step with ⟨τ,e⟩
    cases L with
    | nil => simp [OffShortAliasRimTrace] at h
    | cons y L =>
      cases R with
      | nil => simp [OffShortAliasRimTrace] at h'
      | cons z R =>
        obtain ⟨_,he,_,hTail⟩ := h
        obtain ⟨_,he',_,hTail'⟩ := h'
        have hy : y=z := off_thin_fixed_anchor_edge_injective x (he.symm.trans he')
        subst z
        exact congrArg (List.cons y) (ih y L R hTail hTail')

/-- Splitting at the native cut recovers the original prefixes
and suffixes, including the recorded exit at the common birth. -/
theorem off_thin_native_prefix_suffix_unique (P P' W W' : DegreeGateWord)
    (hlen : P.length=P'.length) (h : P++W=P'++W') : P=P' ∧ W=W' := by
  have H := congrArg (List.take P.length) h
  have hP : P=P' := by
    rw [List.take_append_of_le_length (Nat.le_refl _),
      List.take_append_of_le_length (by omega)] at H
    rw [List.take_length,hlen,List.take_length] at H
    exact H
  subst P'
  exact ⟨rfl,List.append_cancel_left h⟩

/-- The actual positive-word key determines the anchor, both
start labels, and every reached label. This makes the outer
port enumeration injective even across different degree rows. -/
theorem off_thin_native_rim_key_unique
    (e : Edge) (P Q P' Q' W V W' V' : DegreeGateWord)
    (x x' s t s' t' : ℕ) (L R L' R' : List ℕ)
    (hlenP : P.length=P'.length) (hlenQ : Q.length=Q'.length)
    (hWordL : P++W=P'++W') (hWordR : Q++V=Q'++V')
    (hPL : degreeGateWordEnd e P=edge x s) (hPR : degreeGateWordEnd e Q=edge x t)
    (hPL' : degreeGateWordEnd e P'=edge x' s') (hPR' : degreeGateWordEnd e Q'=edge x' t')
    (hL : OffShortAliasRimTrace x s L W) (hR : OffShortAliasRimTrace x t R V)
    (hL' : OffShortAliasRimTrace x' s' L' W') (hR' : OffShortAliasRimTrace x' t' R' V')
    (hNonempty : 0<L.length+R.length) :
    P=P' ∧ Q=Q' ∧ x=x' ∧ s=s' ∧ t=t' ∧ L=L' ∧ R=R' := by
  obtain ⟨hP,hW⟩ := off_thin_native_prefix_suffix_unique P P' W W' hlenP hWordL
  obtain ⟨hQ,hV⟩ := off_thin_native_prefix_suffix_unique Q Q' V V' hlenQ hWordR
  subst P'; subst Q'; subst W'; subst V'
  have hFirst (s s' : ℕ) (A A' : List ℕ) (U : DegreeGateWord)
      (hStart : edge x s=edge x' s') (hA : OffShortAliasRimTrace x s A U)
      (hA' : OffShortAliasRimTrace x' s' A' U) (hNE : A≠[]) : x=x' := by
    cases A with
    | nil => exact (hNE rfl).elim
    | cons a A =>
      cases A' with
      | nil => cases U <;> simp_all [OffShortAliasRimTrace]
      | cons b A' =>
        cases U with
        | nil => simp [OffShortAliasRimTrace] at hA
        | cons step U =>
          rcases step with ⟨τ,e'⟩
          obtain ⟨_,eh,hsa,_⟩ := hA
          obtain ⟨_,eh',_,_⟩ := hA'
          exact off_thin_anchor_of_first_step x x' s s' a b hStart (eh.symm.trans eh') hsa
  have hx : x=x' := by
    by_cases hA : L=[]
    · have hRne : R≠[] := by intro he; simp [hA,he] at hNonempty
      exact hFirst t t' R R' V (hPR.symm.trans hPR') hR hR' hRne
    · exact hFirst s s' L L' W (hPL.symm.trans hPL') hL hL' hA
  subst x'
  have hS := off_thin_fixed_anchor_edge_injective x (hPL.symm.trans hPL')
  have hT := off_thin_fixed_anchor_edge_injective x (hPR.symm.trans hPR')
  subst s'; subst t'
  exact ⟨rfl,rfl,rfl,rfl,rfl,off_thin_trace_reached_injective x s L L' W hL hL',
    off_thin_trace_reached_injective x t R R' V hR hR'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
