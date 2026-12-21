module

public import TrueFourCycleIndependentOffFreshFormalAnchorAtRawWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def OffFreshFormalFocus (S : DegreeGateCoverChart) (a x : ℕ) (p : Edge) : Prop :=
  ∃ b,(p=(a,b) ∨ p=(b,a)) ∧ S.φ b=x

theorem off_fresh_formal_focus_paint (S : DegreeGateCoverChart) (a x : ℕ) (p : Edge)
    (h : OffFreshFormalFocus S a x p) :
    degreeGatePaintEdge S.φ p=canonicalEdge (S.φ a) x := by
  obtain ⟨b,hp,hb⟩ := h
  rcases hp with rfl|rfl
  · simp [degreeGatePaintEdge,canonicalEdge,hb]
  · simp [degreeGatePaintEdge,canonicalEdge,hb,min_comm,max_comm]

def offFreshRawAnchoredWord (anchor : ℕ) (L : List (Offer×ℕ)) : DegreeGateWord :=
  L.map (fun o => (o.1,canonicalEdge anchor o.2))

def offFreshAnchoredTokenStream (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (a : ℕ) : ℕ → DegreeGateWord → List (Offer×ℕ) → Prop
  | _,_,[] => True
  | x,A,(τ,y)::L =>
      (∃ t : Offer,∃ ht : t∈S.roster, degreeGateOfferAddress S hs t ht=(A,τ)) ∧
      degreeGateThird (canonicalEdge (S.φ a) x) τ=y ∧
      canonicalEdge (S.φ a) y∈degreeGateFirstChildren (canonicalEdge (S.φ a) x) τ ∧
      offFreshAnchoredTokenStream S hs a y (A++[(τ,canonicalEdge (S.φ a) y)]) L

/-- Induction through the true native atlas token stream: every
outward step keeps the same *formal* anchor and realizes its specified
physical third label. In the length-zero arm the original focus is
retained, with either ordering. -/
theorem off_fresh_native_anchored_token_stream_lift_ordered
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (a : ℕ) (L : List (Offer×ℕ)) :
    ∀ (x : ℕ) (p : Edge) (hp : p∈S.graph) (A : DegreeGateWord),
      OffFreshFormalFocus S a x p →
      degreeGateResourceAddress S hs p hp=A →
      offFreshAnchoredTokenStream S hs a x A L →
      ∃ e : Edge, ∃ he : e∈S.graph,
        OffFreshFormalFocus S a ((L.map Prod.snd).getLast?.getD x) e ∧
        degreeGateResourceAddress S hs e he=A++offFreshRawAnchoredWord (S.φ a) L ∧
        (L≠[] → e.1=a) := by
  induction L with
  | nil =>
    intro x p hp A hFocus hP _
    exact ⟨p,hp,by simpa [offFreshRawAnchoredWord] using hFocus,
      by simpa [offFreshRawAnchoredWord] using hP,fun hn => (hn rfl).elim⟩
  | cons o L ih =>
    obtain ⟨τ,y⟩ := o
    intro x p hp A hFocus hP hStream
    obtain ⟨⟨t,ht,hToken⟩,hThird,hChild,hRest⟩ := hStream
    have hPhys := off_fresh_formal_focus_paint S a x p hFocus
    have hAnchor : a=p.1 ∨ a=p.2 := by
      obtain ⟨b,hp',_⟩ := hFocus
      rcases hp' with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨hz,hy,hWord⟩ := off_fresh_native_word_step_keeps_formal_anchor
      S hs p hp a y A τ hAnchor hP t ht hToken
      (hPhys.symm ▸ hThird) (hPhys.symm ▸ hChild)
    have hF : OffFreshFormalFocus S a y (a,t.c) := ⟨t.c,Or.inl rfl,hy⟩
    obtain ⟨e,he,hF',hPath,hOrd⟩ := ih y (a,t.c) hz _ hF hWord hRest
    refine ⟨e,he,?_,?_,?_⟩
    · cases L with
      | nil => simpa using hF'
      | cons v L => simpa [List.getLast?] using hF'
    · simpa [offFreshRawAnchoredWord,List.append_assoc] using hPath

    · intro _
      cases L with
      | nil =>
        have hE : e=(a,t.c) := degree_gate_resource_address_injective S hs e (a,t.c) he hz
          ((by simpa [offFreshRawAnchoredWord] using hPath : _=A++[(τ,canonicalEdge (S.φ a) y)]).trans hWord.symm)
        exact congrArg Prod.fst hE
      | cons z Z => exact hOrd (by simp)

theorem off_fresh_native_anchored_token_stream_lift
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (a : ℕ) (L : List (Offer×ℕ))
    (x : ℕ) (p : Edge) (hp : p∈S.graph) (A : DegreeGateWord)
    (hFocus : OffFreshFormalFocus S a x p)
    (hP : degreeGateResourceAddress S hs p hp=A)
    (hStream : offFreshAnchoredTokenStream S hs a x A L) :
    ∃ e : Edge, ∃ he : e∈S.graph,
      OffFreshFormalFocus S a ((L.map Prod.snd).getLast?.getD x) e ∧
      degreeGateResourceAddress S hs e he=A++offFreshRawAnchoredWord (S.φ a) L := by
  obtain ⟨e,he,hEnd,hEq,_⟩ :=
    off_fresh_native_anchored_token_stream_lift_ordered S hs a L x p hp A hFocus hP hStream
  exact ⟨e,he,hEnd,hEq⟩

#print axioms off_fresh_native_anchored_token_stream_lift_ordered
#print axioms off_fresh_native_anchored_token_stream_lift
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
