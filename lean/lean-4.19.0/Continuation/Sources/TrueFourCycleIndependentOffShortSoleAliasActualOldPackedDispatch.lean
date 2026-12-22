module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSigmaRoleFaces
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

private theorem off_short_old_pack_snoc_of_last (A : List ℕ) (y : ℕ)
    (hy : A.getLast?=some y) : ∃ P,A=P++[y] := by
  induction A using List.reverseRecOn with
  | nil => simp at hy
  | append_singleton P v ih =>
    have hv : v=y := by simpa using hy
    exact ⟨P,by rw [hv]⟩

/-- The four physical packed cases share one proof using the
actual top membership and actual equal-terminal paint. In the
right-empty shared case the deleted slot is switched to the
left terminal, not to the inherited right start. -/
theorem off_short_old_oriented_actual_rims_packed
    (U : Finset ℕ) (C : DegreeGateCoverChart) (σ : Offer)
    (s t e f : Edge) (hS : degreeGateBirthChild σ s) (hT : degreeGateBirthChild σ t)
    (W V : List (Offer×Edge)) (hw : OffShortAtlasArm C s W e)
    (hv : OffShortAtlasArm C t V f) (x : ℕ)
    (hxs : x∈offExposeEndpoints s) (hxt : x∈offExposeEndpoints t)
    (hAW : ∀ q∈W,x∈offExposeEndpoints q.2)
    (hAV : ∀ q∈V,x∈offExposeEndpoints q.2)
    (hDis : Disjoint (W.map (fun z=>z.1.c)).toFinset (V.map (fun z=>z.1.c)).toFinset)
    (hInitNe : s ≠ t → offShortFormalOther x s ≠ offShortFormalOther x t)
    (hSeedS : offShortFormalOther x s∈U) (hSeedT : offShortFormalOther x t∈U)
    (hSeedW : ∀ v∈W.map (fun z=>z.1.c),v∈U)
    (hSeedV : ∀ v∈V.map (fun z=>z.1.c),v∈U)
    (hB : offShortFormalOther x e∈U) (hC : offShortFormalOther x f∈U)
    (hBC : offShortFormalOther x e≠offShortFormalOther x f)
    (hMeet : C.φ (offShortFormalOther x e)=C.φ (offShortFormalOther x f))
    (hDefect : U.card-(U.image C.φ).card=1) :
    let p := offShortFormalOther x s
    let q := offShortFormalOther x t
    let L := W.map (fun z=>z.1.c)
    let R := V.map (fun z=>z.1.c)
    let J := offShortAliasJoinedRim ((p::L).map C.φ) ((q::R).map C.φ)
    if s=t then J.dropLast.Nodup else J.Nodup := by
  intro p q L R J
  have hs : s.1≤s.2 := by
    rcases hS with rfl|rfl
    · exact (σ.ab.trans σ.bc).le
    · exact σ.bc.le
  have ht : t.1≤t.2 := by
    rcases hT with rfl|rfl
    · exact (σ.ab.trans σ.bc).le
    · exact σ.bc.le
  have hTop : s.2=t.2 := (degree_gate_child_top σ s hS).trans (degree_gate_child_top σ t hT).symm
  have hLastW := off_short_old_actual_atlas_last_other C s e W hw x hxs hAW
  have hLastV := off_short_old_actual_atlas_last_other C t f V hv x hxt hAV
  by_cases hSame : s=t
  · subst t
    rw [ite_eq_left rfl]
    cases hV : V with
    | nil =>
      have hc : offShortFormalOther x f=offShortFormalOther x s := by
        simpa [hV] using hLastV.symm
      have hW : W≠[] := by
        intro he
        have hb : offShortFormalOther x e=offShortFormalOther x s := by
          simpa [he] using hLastW.symm
        exact hBC (hb.trans hc.symm)
      have hTail : (W.map (fun z=>z.1.c)).getLast?=some (offShortFormalOther x e) := by
        cases W with
        | nil => exact (hW rfl).elim
        | cons z W => simpa using hLastW
      obtain ⟨M,hM⟩ := off_short_old_pack_snoc_of_last (W.map (fun z=>z.1.c))
        (offShortFormalOther x e) hTail
      change (offShortAliasJoinedRim ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
        ((offShortFormalOther x s::V.map (fun z=>z.1.c)).map C.φ)).dropLast.Nodup
      rw [hV,List.map_nil]
      apply off_short_old_actual_shared_empty_right_nodup U C s e W hw x
        (offShortFormalOther x e) M hs hM hSeedS hB
      · rw [←hc]; exact hMeet.symm
      · exact hDefect
      · intro v h
        rcases List.mem_cons.mp h with rfl|h
        · exact hSeedS
        · exact hSeedW v (by rw [hM]; exact List.mem_append_left _ h)
    | cons v V' =>
      have hTail : (V.map (fun z=>z.1.c)).getLast?=some (offShortFormalOther x f) := by
        simpa [hV] using hLastV
      obtain ⟨M,hM⟩ := List.getLast?_eq_some_iff.mp hTail
      exact off_short_old_actual_shared_positive_right_nodup U C s e f W V hw hv x
        (offShortFormalOther x e) (offShortFormalOther x f) M hs hM hDis hB hC hBC hMeet
        hDefect (by
          intro v h
          rcases List.mem_append.mp h with h|h
          · rcases List.mem_cons.mp h with rfl|h
            · exact hSeedS
            · exact hSeedW v h
          · exact hSeedV v (by rw [hM]; exact List.mem_append_left _ (List.mem_reverse.mp h)))
  · rw [ite_eq_right hSame]
    cases hV : V with
    | nil =>
      have hc : offShortFormalOther x f=offShortFormalOther x t := by
        simpa [hV] using hLastV.symm
      change (offShortAliasJoinedRim ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
        ((offShortFormalOther x t::V.map (fun z=>z.1.c)).map C.φ)).Nodup
      rw [hV,List.map_nil]
      apply off_short_old_actual_distinct_empty_right_nodup U C s t e W hw x
        (offShortFormalOther x e) hTop hs ht (hInitNe hSame) hB hSeedT
      · rw [←hc]; exact hBC
      · rw [←hc]; exact hMeet
      · exact hDefect
      · intro v h
        rcases List.mem_cons.mp h with rfl|h
        · exact hSeedS
        · exact hSeedW v h
    | cons v V' =>
      have hTail : (V.map (fun z=>z.1.c)).getLast?=some (offShortFormalOther x f) := by
        simpa [hV] using hLastV
      obtain ⟨M,hM⟩ := List.getLast?_eq_some_iff.mp hTail
      refine off_short_old_actual_distinct_positive_right_nodup U C s t e f W V hw hv x
        (offShortFormalOther x e) (offShortFormalOther x f) M hTop hs ht (hInitNe hSame)
        hM hDis hB hC hBC hMeet hDefect ?_
      intro v h
      rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_cons.mp h with rfl|h
          · exact hSeedS
          · exact hSeedW v h
        · exact hSeedV v (by rw [hM]; exact List.mem_append_left _ (List.mem_reverse.mp h))
      · have he : v=offShortFormalOther x t := by simpa using h
        exact he.symm ▸ hSeedT

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
