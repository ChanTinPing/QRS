module

public import TrueFourCycleThinPositivePorts
public import TrueFourCycleIndependentOffShortForwardFaceFootprint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_prefix_enrol (e f : Edge) (U : Finset ℕ) (τ : Offer)
    (he : e∈τ.edges) (hf : f∈τ.edges) (hE : ({e.1,e.2}:Finset ℕ)⊆U) :
    U∪faceVerts τ=insert (degreeGateThird e τ) U ∧
      ({f.1,f.2}:Finset ℕ)⊆insert (degreeGateThird e τ) U ∧
      faceVerts τ⊆insert (degreeGateThird e τ) U := by
  have hFace := off_faceVerts_eq_endpoints_third τ e he
  have hUF : U∪faceVerts τ=insert (degreeGateThird e τ) U := by
    rw [hFace]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    have h₁ : e.1∈U := hE (by simp)
    have h₂ : e.2∈U := hE (by simp)
    constructor
    · rintro (hx|rfl|rfl|rfl)
      · exact Or.inr hx
      · exact Or.inr h₁
      · exact Or.inr h₂
      · exact Or.inl rfl
    · rintro (rfl|hx)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl hx
  have hSub : faceVerts τ⊆insert (degreeGateThird e τ) U :=
    hUF ▸ Finset.subset_union_right
  have hF := face_edge_endpoints (mem_faceEdges.mpr hf)
  refine ⟨hUF,?_,hSub⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hSub hF.1
  · exact hSub hF.2

theorem off_thin_allowed_prefix_footprint_upper
    (T : Finset Offer) (e : Edge) (U : Finset ℕ) (p : Option Offer)
    (W : DegreeGateWord) (hE : ({e.1,e.2}:Finset ℕ)⊆U)
    (hW : degreeGateAllowedWord T e p W) : (U∪offRawFaceVerts W).card≤U.card+W.length := by
  have hF := off_native_raw_forward_face_footprint T W e p hW
  have hEq : U∪offRawFaceVerts W=U∪((degreeGatePhysicalWordLabels e W).map Prod.fst).toFinset := by
    calc
      _ = U∪(({e.1,e.2}:Finset ℕ)∪offRawFaceVerts W) := by
        rw [←Finset.union_assoc,Finset.union_eq_left.mpr hE]
      _ = U∪(({e.1,e.2}:Finset ℕ)∪((degreeGatePhysicalWordLabels e W).map Prod.fst).toFinset) := by
        rw [hF]
      _ = _ := by rw [←Finset.union_assoc,Finset.union_eq_left.mpr hE]
  rw [hEq]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact (List.toFinset_card_le _).trans (by simp)

private theorem off_thin_clean_trunk_cons_iff (T : Finset Offer) (k : ℕ)
    (e f : Edge) (U : Finset ℕ) (τ σ : Offer) (W : DegreeGateWord) :
    ((τ,f)::W,σ)∈offThinCleanTrunkRoster T (k+1) e U ↔
      τ∈offThinCleanTrunkRow T e U ∧ f∈τ.edges.toFinset.erase e ∧
        (W,σ)∈offThinCleanTrunkRoster T k f (insert (degreeGateThird e τ) U) := by
  rw [offThinCleanTrunkRoster]
  constructor
  · intro h
    obtain ⟨ρ,hρ,hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨g,hg,hM⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨⟨V,κ⟩,hV,hEq⟩ := Finset.mem_map.mp hM
    change ((ρ,g)::V,κ)=((τ,f)::W,σ) at hEq
    injection hEq with hL hκ
    obtain ⟨hStep,hRest⟩ := List.cons.inj hL
    injection hStep with hτρ hgf
    subst ρ; subst g; subst V; subst κ
    exact ⟨hρ,hg,hV⟩
  · rintro ⟨hτ,hf,hW⟩
    exact Finset.mem_biUnion.mpr ⟨τ,hτ,Finset.mem_biUnion.mpr
      ⟨f,hf,Finset.mem_map.mpr ⟨(W,σ),hW,rfl⟩⟩⟩

/-- A true positive prefix has exactly the maximum raw physical
footprint iff it belongs to the independently counted fresh trunk
catalogue. The final common offer is tested against that same set. -/
theorem off_thin_clean_trunk_roster_spec (T : Finset Offer) (W : DegreeGateWord) :
    ∀ (k : ℕ) (e : Edge) (U : Finset ℕ) (p : Option Offer) (σ : Offer),
    ({e.1,e.2}:Finset ℕ)⊆U →
    (∀ τ∈p,faceVerts τ⊆U) →
    ((W,σ)∈offThinCleanTrunkRoster T k e U ↔
      W.length=k ∧ degreeGateAllowedWord T e p W ∧
      (U∪offRawFaceVerts W).card=U.card+k ∧
      σ∈offThinCleanTrunkRow T (degreeGateWordEnd e W) (U∪offRawFaceVerts W)) := by
  induction W with
  | nil =>
    intro k e U p σ _ _
    cases k with
    | zero =>
      simp only [offThinCleanTrunkRoster,offRawFaceVerts,degreeGateWordEnd,degreeGateAllowedWord,
        Finset.union_empty,List.length_nil,Nat.add_zero,true_and,Finset.mem_map]
      constructor
      · rintro ⟨τ,hτ,hEq⟩
        have heq : τ = σ := congrArg Prod.snd hEq
        subst σ
        exact hτ
      · intro hσ
        exact ⟨σ,hσ,rfl⟩
    | succ k =>
      simp only [offThinCleanTrunkRoster,List.length_nil,show ¬(0:ℕ)=k+1 by omega,false_and,iff_false]
      intro h
      obtain ⟨τ,_,hτ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hτ
      obtain ⟨V,_,hEq⟩ := Finset.mem_map.mp hf
      have hWord : (τ,f)::V.1 = [] := congrArg (fun x : DegreeGateWord × Offer => x.1) hEq
      cases hWord
  | cons st W ih =>
    rcases st with ⟨τ,f⟩
    intro k e U p σ hE hp
    cases k with
    | zero =>
      simp only [offThinCleanTrunkRoster,List.length_cons,Nat.succ_ne_zero,false_and,iff_false,
        Finset.mem_map]
      rintro ⟨κ,_,hEq⟩
      have hWord : [] = (τ,f)::W := congrArg (fun x : DegreeGateWord × Offer => x.1) hEq
      cases hWord
    | succ k =>
      rw [off_thin_clean_trunk_cons_iff]
      let X := insert (degreeGateThird e τ) U
      have hGeom (he : e∈τ.edges) (hf : f∈τ.edges) := off_thin_prefix_enrol e f U τ he hf hE
      have hRaw (he : e∈τ.edges) (hf : f∈τ.edges) :
          U∪offRawFaceVerts ((τ,f)::W)=X∪offRawFaceVerts W := by
        change U∪(faceVerts τ∪offRawFaceVerts W)=X∪offRawFaceVerts W
        rw [←Finset.union_assoc,(hGeom he hf).1]
      have hEnd : degreeGateWordEnd e ((τ,f)::W) = degreeGateWordEnd f W := by
        simpa [degreeGateWordEnd] using degree_gate_word_end_append e [(τ,f)] W
      have hCase (he : e∈τ.edges) (hf : f∈τ.edges) :=
        ih k f X (some τ) σ (hGeom he hf).2.1
          (fun ρ hρ => by
            have h : τ=ρ := by simpa using hρ
            subst ρ
            exact (hGeom he hf).2.2)
      constructor
      · rintro ⟨hτ,hF,hTail⟩
        obtain ⟨hLive,he,hFresh⟩ := Finset.mem_filter.mp hτ
        obtain ⟨hNe,hf⟩ := Finset.mem_erase.mp hF
        have hf' := List.mem_toFinset.mp hf
        obtain ⟨hLen,hAllowed,hCard,hSigma⟩ := (hCase he hf').mp hTail
        have hParent : some τ≠p := by
          intro h
          have hIn : τ∈p := by rw [←h]; simp
          apply hFresh
          exact hp τ hIn (by rw [off_faceVerts_eq_endpoints_third τ e he]; simp)
        refine ⟨by simp [hLen],⟨hLive,hParent,he,hf',hNe,hAllowed⟩,?_,?_⟩
        · rw [hRaw he hf',hCard]
          unfold X
          rw [Finset.card_insert_of_notMem hFresh]
          omega
        · simpa only [hEnd,hRaw he hf'] using hSigma
      · rintro ⟨hLen,⟨hLive,hParent,he,hf,hNe,hAllowed⟩,hCard,hSigma⟩
        have hW : W.length=k := by simpa using hLen
        have hCard' : (X∪offRawFaceVerts W).card=U.card+(k+1) := by rwa [←hRaw he hf]
        have hUpper := off_thin_allowed_prefix_footprint_upper T f X (some τ) W
          (hGeom he hf).2.1 hAllowed
        have hFresh : degreeGateThird e τ∉U := by
          intro h
          have hX : X=U := Finset.insert_eq_of_mem h
          rw [hCard',hX,hW] at hUpper
          omega
        have hCount : (X∪offRawFaceVerts W).card=X.card+k := by
          rw [hCard']
          unfold X
          rw [card_insert_of_notMem hFresh]
          omega
        have hSigma' : σ∈offThinCleanTrunkRow T (degreeGateWordEnd f W) (X∪offRawFaceVerts W) := by
          simpa only [hEnd,hRaw he hf] using hSigma
        exact ⟨Finset.mem_filter.mpr ⟨hLive,he,hFresh⟩,
          Finset.mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hf⟩,
          (hCase he hf).mpr ⟨hW,hAllowed,hCount,hSigma'⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
