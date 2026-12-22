module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkVisitedAddresses
public import TrueFourCycleIndependentOffRawAtomCleanPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_clean_root_trace_arm_faces
    (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W) (hx : x∉s::L) :
    ∀ w∈W,∃ u v,edge u v∈offShortAliasRimPathEdges (s::L) ∧
      u≠x ∧ v≠x ∧ faceVerts w.1={x,u,v} := by
  induction L generalizing s W with
  | nil => cases W <;> simp [OffShortAliasRimTrace] at hW ⊢
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hW
    | cons q W =>
      obtain ⟨hF,_,_,hTail⟩ := hW
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨s,y,mem_insert_self _ _,fun h=>hx (h.symm ▸ List.mem_cons_self),
          fun h=>hx (h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self),hF⟩
      · obtain ⟨u,v,hEdge,hu,hv,hR⟩ := ih y W hTail
          (fun h=>hx (List.mem_cons_of_mem _ h)) w hw
        exact ⟨u,v,mem_insert_of_mem hEdge,hu,hv,hR⟩

private theorem off_native_root_other_terminal_address
    (x s y : ℕ) (A B : List ℕ) (V W O : DegreeGateWord)
    (hA : OffShortAliasRimTrace x s A V) (hB : OffShortAliasRimTrace x s B W)
    (hNDB : (s::B).Nodup) (hXB : x∉s::B) (hY : (s::A).getLast?=some y)
    (hDis : ∀ v∈A,∀ u∈B,v≠u)
    (hNDA : (s::A).Nodup)
    (hVisit : DegreeGateSpineVisits (edge x s) W O)
    (hEnd : degreeGateWordEnd (edge x s) O=edge x y) : O=V := by
  have hIn : y∈s::B := by
    rcases off_native_clean_root_visited_focus x s B W O hB hNDB hXB hVisit with h|h
    · obtain ⟨v,hv,hEq⟩ := h
      have hV : y=v := (edge_eq_iff.mp (hEnd.symm.trans hEq)).elim And.right
        (fun H=>H.2.trans H.1)
      simpa [hV] using hv
    · rw [hEnd] at h
      exact False.elim (hXB (off_native_clean_path_edge_vertices _ x y h).1)
  have hA0 : A=[] := by
    cases A with
    | nil => rfl
    | cons a A =>
      have hTail : (a::A).getLast?=some y := by simpa using hY
      obtain ⟨hN,hE⟩ := List.mem_getLast?_eq_getLast (show y∈(a::A).getLast? by simp [hTail])
      have hAY : y∈a::A := by rw [hE]; exact List.getLast_mem _
      rcases List.mem_cons.mp hIn with rfl|hyB
      · exact False.elim ((List.nodup_cons.mp hNDA).1 hAY)
      · exact False.elim (hDis y hAY y hyB rfl)
  subst A
  have hV0 : V=[] := by cases V <;> simp [OffShortAliasRimTrace] at hA ⊢
  have hSY : s=y := by simpa using hY
  rw [hV0]
  exact (off_native_clean_root_visited_addresses x s B W O hB hNDB hXB hVisit).1 (hSY.symm ▸ hEnd)

/-- No other physical switched-type atom occurs at any root of a
visited row. Ancestors on either positive arm, selected marks,
and off-row siblings use their original admissions. -/
theorem off_native_true_root_clean_atom_inputs
    (T : Finset Offer) (d : ℕ) (x s y z : ℕ) (A B : List ℕ)
    (V W : DegreeGateWord) (τ : Offer)
    (hV : OffShortAliasRimTrace x s A V) (hW : OffShortAliasRimTrace x s B W)
    (hND : (s::A++B).Nodup) (hX : x∉s::A++B) (hMin : 2≤A.length+B.length)
    (hy : (s::A).getLast?=some y) (hz : (s::B).getLast?=some z)
    (hyz : y≠z) (hFace : faceVerts τ={x,y,z})
    (hNe : V≠W) (hm : (V,τ)∈degreeGateDirectRoster T d (edge x s) none)
    (hn : (W,τ)∈degreeGateDirectRoster T d (edge x s) none) :
    OffNativeRawAtomClean T d (edge x s,(V,W),τ) := by
  let U := degreeGateDirectRoster T d (edge x s) none
  let m : DegreeGateWordOffer := (V,τ)
  let n : DegreeGateWordOffer := (W,τ)
  have hNo := List.nodup_cons.mp hND
  have hD := List.nodup_append'.mp hNo.2
  have hDis := List.disjoint_iff_ne.mp hD.2.2
  have hNDA : (s::A).Nodup := List.nodup_cons.mpr ⟨fun h=>hNo.1 (List.mem_append_left _ h),hD.1⟩
  have hNDB : (s::B).Nodup := List.nodup_cons.mpr ⟨fun h=>hNo.1 (List.mem_append_right _ h),hD.2.1⟩
  have hXA : x∉s::A := by
    intro h
    exact hX (by
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hXB : x∉s::B := by
    intro h
    exact hX (by
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hYmem : y∈s::A := off_native_root_last_mem hy
  have hZmem : z∈s::B := off_native_root_last_mem hz
  have hxy : x≠y := fun h=>hXA (h.symm ▸ hYmem)
  have hxz : x≠z := fun h=>hXB (h.symm ▸ hZmem)
  obtain ⟨hSeamA,hSeamB⟩ := off_native_true_root_clean_seam_absent s y z A B hND hMin hy hz
  obtain ⟨hNoV,_⟩ := off_native_clean_root_seam_omits_mark x y z V _ τ hFace hxy.symm hxz.symm
    hSeamA (off_native_clean_root_trace_arm_faces x s A V hV hXA)
  obtain ⟨hNoW,_⟩ := off_native_clean_root_seam_omits_mark x y z W _ τ hFace hxy.symm hxz.symm
    hSeamB (off_native_clean_root_trace_arm_faces x s B W hW hXB)
  have hPos : ∀ o∈degreeGatePositiveSelected U m n,o.2≠τ := by
    intro o ho h
    rcases (mem_filter.mp ho).2 with ⟨r,R,he⟩|⟨r,R,he⟩
    · change (o.1++[(o.2,r)])++R=V at he
      have hm : (o.2,r)∈V := by
        rw [←he]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      exact hNoV (o.2,r) hm h
    · change (o.1++[(o.2,r)])++R=W at he
      have hm : (o.2,r)∈W := by
        rw [←he]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      exact hNoW (o.2,r) hm h
  obtain ⟨hmn,hnm⟩ := off_fresh_atom_clean_marks_incomparable T d (edge x s) none m n τ hm hn
    (fun h=>hNe (congrArg Prod.fst h)) rfl rfl hPos
  have hFaceE : faceEdges τ={edge x y,edge x z,edge y z} := by
    apply faceEdges_eq_of_three (t:=τ) (x:=x) (y:=y) (z:=z) _ _ _ hxy hxz hyz <;>
      rw [hFace] <;> simp
  refine ⟨hmn,hnm,hPos,?_⟩
  intro o ho hτ
  obtain ⟨hU,hVisit,hmCone,hnCone⟩ := mem_filter.mp ho
  have hEnd := (degree_gate_direct_roster_spec T d (edge x s) none o.1 o.2).mp hU |>.2.2.2.2
  rw [hτ,←List.mem_toFinset,show τ.edges.toFinset=faceEdges τ from rfl,hFaceE] at hEnd
  simp only [mem_insert,mem_singleton] at hEnd
  have hEither : o.1=V ∨ o.1=W := by
    rcases hVisit with hv|hw
    · rcases hEnd with h|h|h
      · exact Or.inl ((off_native_clean_root_visited_addresses x s A V o.1 hV hNDA hXA hv).2 y hy h)
      · exact Or.inr (off_native_root_other_terminal_address x s z B A W V o.1 hW hV hNDA hXA hz
          (fun v hv u hu=>(hDis u hu v hv).symm) hNDB hv h)
      · rcases off_native_clean_root_visited_focus x s A V o.1 hV hNDA hXA hv with hv'|hv'
        · obtain ⟨v,_,hE⟩ := hv'
          exact False.elim ((edge_eq_iff.mp (h.symm.trans hE)).elim
            (fun H=>hxy H.1.symm) (fun H=>hxz H.2.symm))
        · exact False.elim (hSeamA (h ▸ hv'))
    · rcases hEnd with h|h|h
      · exact Or.inl (off_native_root_other_terminal_address x s y A B V W o.1 hV hW hNDB hXB hy
          hDis hNDA hw h)
      · exact Or.inr ((off_native_clean_root_visited_addresses x s B W o.1 hW hNDB hXB hw).2 z hz h)
      · rcases off_native_clean_root_visited_focus x s B W o.1 hW hNDB hXB hw with hw'|hw'
        · obtain ⟨v,_,hE⟩ := hw'
          exact False.elim ((edge_eq_iff.mp (h.symm.trans hE)).elim
            (fun H=>hxy H.1.symm) (fun H=>hxz H.2.symm))
        · exact False.elim (hSeamB (h ▸ hw'))
  exact hEither.elim (fun h=>hmCone (Or.inl (Prod.ext h hτ))) (fun h=>hnCone (Or.inl (Prod.ext h hτ)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
