module

public import TrueFourCycleIndependentOffNativeSharedUnequalActualPrefixAnchor
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkRecognize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_native_atlas_arm_append (C : DegreeGateCoverChart)
    (s t u : Edge) (A B : List (Offer×Edge))
    (hA : OffShortAtlasArm C s A t) (hB : OffShortAtlasArm C t B u) :
    OffShortAtlasArm C s (A++B) u := by
  induction hA with
  | empty => exact hB
  | step ht hc hTail ih => exact OffShortAtlasArm.step ht hc (ih hB)

theorem off_native_atlas_paint_append (C : DegreeGateCoverChart)
    (A B : List (Offer×Edge)) :
    offShortAtlasPaintArm C (A++B)=offShortAtlasPaintArm C A++offShortAtlasPaintArm C B := by
  induction A with
  | nil => rfl
  | cons z A ih => simp [offShortAtlasPaintArm,ih]

/-- Exact globally ordered actual wire: after the first posttrunk
positive entry on a common-anchor arm, every recorded bit is true.
The chronological slot is in the original full word, not a rerooted
code with a changed fallback. -/
theorem off_native_actual_word_forced_after_prefix
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (hs₀ : s∈C.graph) (he : e∈C.graph)
    (A : List (Offer×Edge)) (hA : OffShortAtlasArm C s A e)
    (x : ℕ) (hx : x∈offExposeEndpoints s) (hKeep : ∀ p∈A,x∈offExposeEndpoints p.2)
    (root : Edge) (hr : C.φ 0=root.1) (hr' : C.φ 1=root.2) :
    ∀ j, (degreeGateResourceAddress C hs s hs₀).length<j →
      ∀ bit,(degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[j]?=some bit→bit.2=true := by
  obtain ⟨p,hp,hPA,P,hP,hPP⟩ := off_short_actual_atlas_prefix_resource C hs []
    (degreeGateResourceAddress C hs s hs₀) s hs₀ rfl
  have hp0 : p=(0,1) := by
    by_contra hn
    rw [degree_gate_resource_address_step C hs p hp hn] at hPA
    have hLen := congrArg List.length hPA
    simp at hLen
  subst p
  have hLen : (degreeGateResourceAddress C hs s hs₀).length=P.length := by
    rw [←hPP]
    simp [offShortAtlasPaintArm]
  have hWord := off_short_actual_atlas_arm_address C hs s e A hA hs₀ he
  have hAll := off_native_atlas_oriented_word C (0,1) e (P++A)
    (off_native_atlas_arm_append C (0,1) s e P A hP hA)
  rw [off_native_atlas_paint_append, hPP,←hWord] at hAll
  change degreeGateOrientedWords (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs e he)=_ at hAll
  rw [hr,hr',List.map_append] at hAll
  intro j hj bit hb
  rw [hLen] at hj
  rw [hAll,List.getElem?_append_right (by simpa using hj.le)] at hb
  cases hA with
  | empty => simp at hb
  | step ht hc hTail =>
    rename_i τ t A
    have hIn : x∈offExposeEndpoints (degreeGateBirthParent τ) := hx
    have hOut : x∈offExposeEndpoints t := hKeep _ List.mem_cons_self
    have htX : t.1=x := by
      rcases hc with h|h <;> rw [h] at hOut ⊢ <;>
        simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hIn hOut
      all_goals have := τ.ab; have := τ.bc; omega
    have hPos : 0<j-P.length := by omega
    have hGet :
        (A.map (fun z : Offer×Edge=>(C.φ z.1.c,decide (z.2.1=z.1.a))))[j-P.length-1]? = some bit := by
      cases hIx : j-P.length with
      | zero => omega
      | succ q => simpa [hIx] using hb
    have hBits := off_native_atlas_anchor_bits_true C t e A hTail x htX
      (fun p hp=>hKeep p (List.mem_cons_of_mem _ hp))
    rw [off_native_atlas_oriented_word C t e A hTail] at hBits
    exact hBits bit (List.mem_of_getElem? hGet)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
