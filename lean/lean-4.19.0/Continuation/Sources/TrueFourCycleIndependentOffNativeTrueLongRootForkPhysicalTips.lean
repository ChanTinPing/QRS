module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRawGraft
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartLabels
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeRootRawBirthTips : Edge→DegreeGateWord→List ℕ
  | _,[]=>[]
  | e,p::W=>degreeGateThird e p.1::offNativeRootRawBirthTips p.2 W

theorem off_native_three_face_exact_third (q : Offer) (x s y : ℕ)
    (hxs : x≠s) (hxy : x≠y) (hsy : s≠y)
    (h : faceVerts q={x,s,y}) : degreeGateThird (edge x s) q=y := by
  have hE : edge x s∈q.edges := by
    apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxs⟩) <;> rw [h] <;> simp
  have hy : y∈faceVerts q := by rw [h]; simp
  simp only [faceVerts,mem_insert,mem_singleton] at hy
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hE
  have ha := q.ab
  have hb := q.bc
  rcases hE with hE|hE|hE
  · have h' : edge x s=edge q.a q.b := by rwa [edge_of_le ha.le]
    rcases edge_eq_iff.mp h' with h'|h' <;> obtain ⟨h₁,h₂⟩ := h' <;>
      rw [degreeGateThird,ite_eq_left hE] <;> omega
  · have h' : edge x s=edge q.b q.c := by rwa [edge_of_le hb.le]
    have he₁ : edge x s≠(q.a,q.b) := by rw [hE]; intro hh; have := congrArg Prod.fst hh; omega
    rcases edge_eq_iff.mp h' with h'|h' <;> obtain ⟨h₁,h₂⟩ := h' <;>
      rw [degreeGateThird,ite_eq_right he₁,ite_eq_left hE] <;> omega
  · have h' : edge x s=edge q.a q.c := by rwa [edge_of_le (ha.trans hb).le]
    have he₁ : edge x s≠(q.a,q.b) := by rw [hE]; intro hh; have := congrArg Prod.snd hh; omega
    have he₂ : edge x s≠(q.b,q.c) := by rw [hE]; intro hh; have := congrArg Prod.fst hh; omega
    rcases edge_eq_iff.mp h' with h'|h' <;> obtain ⟨h₁,h₂⟩ := h' <;>
      rw [degreeGateThird,ite_eq_right he₁,ite_eq_right he₂] <;> omega

/-- Read birth labels without reordering root endpoints. The
joined walk specifies exactly all new physical labels. -/
theorem off_native_root_link_rim_reads_tips (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (hTrace : OffShortAliasRimTrace x s L W) (hND : (s::L).Nodup) (hX : x∉s::L) :
    offNativeRootRawBirthTips (edge x s) W=L := by
  induction L generalizing s W with
  | nil => cases W <;> simp [OffShortAliasRimTrace,offNativeRootRawBirthTips] at hTrace ⊢
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hTrace
    | cons w W =>
      obtain ⟨hf,he,hne,hTail⟩ := hTrace
      have hxs : x≠s := fun h=>hX (h ▸ List.mem_cons_self)
      have hxy : x≠y := fun h=>hX (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [offNativeRootRawBirthTips,he,off_native_three_face_exact_third w.1 x s y hxs hxy hne hf,
        List.cons.injEq,true_and]
      exact ih y W hTail (List.nodup_cons.mp hND).2 (fun h=>hX (List.mem_cons_of_mem _ h))

theorem off_native_root_raw_tips_oriented (T : Finset Offer) (root : Edge) (p : Option Offer)
    (W : DegreeGateWord) (h : degreeGateAllowedWord T (degreeGateOrderedState root) p W) :
    (degreeGateOrientedWords root W).map Prod.fst=offNativeRootRawBirthTips (degreeGateOrderedState root) W := by
  induction W generalizing root p with
  | nil => rfl
  | cons w W ih =>
    obtain ⟨_,_,hE,hChild,hNe,hW⟩ := h
    let b := degreeGateOrientedLabel root w
    let next := degreeGateOrientedNext root b
    have hn := degree_gate_oriented_child_sound root w hE
      (mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hChild⟩)
    let v := degreeGateThird (degreeGateOrderedState root) w.1
    change v :: (degreeGateOrientedWords next W).map Prod.fst =
      v :: offNativeRootRawBirthTips w.2 W
    rw [←hn] at hW ⊢
    exact congrArg (List.cons v) (ih next (some w.1) hW)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
