module

public import TrueFourCycleThinCleanTrunkSpec
public import TrueFourCycleThinNativeKeyUnique
public import TrueFourCycleThinSelectorRawFields
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offThinTrunkFootprint (e : Edge) (D : DegreeGateWord) : Finset ℕ :=
  ({e.1,e.2}:Finset ℕ)∪offRawFaceVerts D

theorem off_thin_snoc_prefix_footprint (e : Edge) (D : DegreeGateWord) (σ : Offer)
    (g f : Edge) :
    offNativePairFootprint e (D++[(σ,g)]) (D++[(σ,f)]) =
      offThinTrunkFootprint e D∪faceVerts σ := by
  simp only [offNativePairFootprint,offThinTrunkFootprint,off_raw_faceVerts_append,
    offRawFaceVerts,Finset.union_empty]
  ext z
  simp only [Finset.mem_union]
  tauto

private theorem off_thin_offer_face_in_raw (D : DegreeGateWord) {a : Offer×Edge}
    (ha : a∈D) : faceVerts a.1⊆offRawFaceVerts D := by
  induction D with
  | nil => simp at ha
  | cons f D ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Finset.subset_union_left
    · exact (ih ha).trans Finset.subset_union_right

private theorem off_thin_terminal_parent_not_row
    (T : Finset Offer) (e : Edge) (D : DegreeGateWord) (σ : Offer)
    (hσ : σ∈offThinCleanTrunkRow T (degreeGateWordEnd e D) (offThinTrunkFootprint e D)) :
    some σ≠degreeGateWordLast none D := by
  intro h
  cases hP : D.getLast? with
  | none => simp [degreeGateWordLast,hP] at h
  | some a =>
    have ha : a∈D := List.mem_of_getLast? hP
    have hEq : σ=a.1 := by simpa [degreeGateWordLast,hP] using h
    obtain ⟨_,he,hNew⟩ := Finset.mem_filter.mp hσ
    apply hNew
    have hZ : degreeGateThird (degreeGateWordEnd e D) σ∈faceVerts σ := by
      rw [off_faceVerts_eq_endpoints_third σ (degreeGateWordEnd e D) he]
      simp
    rw [hEq] at hZ ⊢
    exact Finset.mem_union_right _ (off_thin_offer_face_in_raw D ha hZ)

private theorem off_thin_positive_port_parent_face (σ : Offer) (x s : ℕ)
    (hf : edge x s∈σ.edges) :
    faceVerts σ={x,s,degreeGateThird (edge x s) σ} := by
  have h := off_faceVerts_eq_endpoints_third σ (edge x s) hf
  rcases le_total x s with hs|hs
  · rw [edge_of_le hs] at h ⊢
    exact h
  · rw [edge_comm,edge_of_le hs] at h ⊢
    rw [Finset.insert_comm]
    exact h

theorem off_thin_native_common_port_iff
    (T : Finset Offer) (e : Edge) (hE : e.1≠e.2) (D : DegreeGateWord) (σ : Offer)
    (k x s t : ℕ) :
    let f := degreeGateWordEnd e D
    let P := D++[(σ,edge x s)]
    let Q := D++[(σ,edge x t)]
    let B := offNativePairFootprint e P Q
    (D,σ)∈offThinCleanTrunkRoster T k e {e.1,e.2} ∧
      (x,s,t)∈offThinPositivePortRoster f.1 f.2 (degreeGateThird f σ) ↔
    D.length=k ∧ degreeGateAllowedWord T e none P ∧
      degreeGateAllowedWord T e none Q ∧ B.card=3+k := by
  intro f P Q B
  let U := offThinTrunkFootprint e D
  have hCardRoot : ({e.1,e.2}:Finset ℕ).card=2 := by
    rw [Finset.card_insert_of_not_mem (by simpa using hE),Finset.card_singleton]
  have hTrunk := off_thin_clean_trunk_roster_spec T D k e {e.1,e.2} none σ
    (Finset.Subset.refl _) (by simp)
  have hB : B=U∪faceVerts σ := off_thin_snoc_prefix_footprint e D σ (edge x s) (edge x t)
  constructor
  · rintro ⟨hD,hPort⟩
    obtain ⟨hLen,hAllowed,hCard,hσ⟩ := hTrunk.mp hD
    obtain ⟨hLive,he,hNew⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hg,hf⟩ := ((off_thin_actual_positive_port_card σ f he).2 x s t).mp hPort
    obtain ⟨hNg,hg⟩ := Finset.mem_erase.mp hg
    obtain ⟨hNf,hf⟩ := Finset.mem_erase.mp hf
    have hg' := List.mem_toFinset.mp hg
    have hf' := List.mem_toFinset.mp hf
    have hParent := off_thin_terminal_parent_not_row T e D σ hσ
    have hEnd := off_thin_allowed_end_subset_footprint T e D none hAllowed
    have hEnrol := (off_thin_prefix_enrol f (edge x s) U σ he hg' hEnd).1
    refine ⟨hLen,(degree_gate_allowed_word_snoc T D e none σ (edge x s)).mpr
        ⟨hAllowed,hLive,hParent,he,hg',hNg⟩,
      (degree_gate_allowed_word_snoc T D e none σ (edge x t)).mpr
        ⟨hAllowed,hLive,hParent,he,hf',hNf⟩,?_⟩
    change degreeGateThird f σ ∉ U at hNew
    rw [hB,hEnrol,Finset.card_insert_of_not_mem hNew]
    change U.card=({e.1,e.2}:Finset ℕ).card+k at hCard
    rw [hCard,hCardRoot]
    omega
  · rintro ⟨hLen,hP,hQ,hCount⟩
    obtain ⟨hAllowed,hLive,_,he,hg,hNg⟩ :=
      (degree_gate_allowed_word_snoc T D e none σ (edge x s)).mp hP
    obtain ⟨_,_,_,_,hf,hNf⟩ :=
      (degree_gate_allowed_word_snoc T D e none σ (edge x t)).mp hQ
    have hEnd := off_thin_allowed_end_subset_footprint T e D none hAllowed
    have hEnrol := (off_thin_prefix_enrol f (edge x s) U σ he hg hEnd).1
    have hUpper := off_thin_allowed_prefix_footprint_upper T e {e.1,e.2} none D (Finset.Subset.refl _) hAllowed
    change U.card≤({e.1,e.2}:Finset ℕ).card+D.length at hUpper
    rw [hCardRoot,hLen] at hUpper
    rw [hB,hEnrol] at hCount
    have hNew : degreeGateThird f σ∉U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at hCount
      omega
    have hCard : U.card=({e.1,e.2}:Finset ℕ).card+k := by
      rw [hCardRoot]
      rw [Finset.card_insert_of_not_mem hNew] at hCount
      omega
    exact ⟨hTrunk.mpr ⟨hLen,hAllowed,hCard,Finset.mem_filter.mpr ⟨hLive,he,hNew⟩⟩,
      ((off_thin_actual_positive_port_card σ f he).2 x s t).mpr
        ⟨Finset.mem_erase.mpr ⟨hNg,List.mem_toFinset.mpr hg⟩,
         Finset.mem_erase.mpr ⟨hNf,List.mem_toFinset.mpr hf⟩⟩⟩

/-- All hypotheses needed to graft a masked physical rim are obtained
from a literal clean-trunk catalogue entry and one of its six ports. -/
theorem off_thin_counted_common_port_admission
    (T : Finset Offer) (e : Edge) (hE : e.1≠e.2) (D : DegreeGateWord) (σ : Offer)
    (k x s t : ℕ)
    (hD : (D,σ)∈offThinCleanTrunkRoster T k e {e.1,e.2})
    (hPort : let f := degreeGateWordEnd e D
      (x,s,t)∈offThinPositivePortRoster f.1 f.2 (degreeGateThird f σ)) :
    let P := D++[(σ,edge x s)]
    let Q := D++[(σ,edge x t)]
    let B := offNativePairFootprint e P Q
    let p := degreeGateThird (edge x s) σ
    let q := degreeGateThird (edge x t) σ
    D.length=k ∧ OffThinCommonPrefixPair P Q ∧
      degreeGateAllowedWord T e none P ∧ degreeGateAllowedWord T e none Q ∧
      degreeGateWordEnd e P=edge x s ∧ degreeGateWordEnd e Q=edge x t ∧
      (P=Q→s=t) ∧ OffThinLinkParent x s (some p) (degreeGateWordLast none P) ∧
      OffThinLinkParent x t (some q) (degreeGateWordLast none Q) ∧
      B.card=3+k ∧ ({x,s}:Finset ℕ)⊆B ∧ ({x,t}:Finset ℕ)⊆B ∧ p∈B ∧ q∈B := by
  intro P Q B p q
  obtain ⟨hLen,hP,hQ,hB⟩ := (off_thin_native_common_port_iff T e hE D σ k x s t).mp ⟨hD,hPort⟩
  have hp : degreeGateWordEnd e P=edge x s := by
    unfold P
    rw [degree_gate_word_end_append]
    rfl
  have hq : degreeGateWordEnd e Q=edge x t := by
    unfold Q
    rw [degree_gate_word_end_append]
    rfl
  have hSt (H : P=Q) : s=t :=
    off_thin_fixed_anchor_edge_injective x (hp.symm.trans ((congrArg (degreeGateWordEnd e) H).trans hq))
  have hPair : OffThinCommonPrefixPair P Q := by
    by_cases h : edge x s=edge x t
    · exact Or.inl (by simp [P,Q,h])
    · exact Or.inr ⟨D,σ,edge x s,edge x t,h,rfl,rfl⟩
  have hg := (degree_gate_allowed_word_snoc T D e none σ (edge x s)).mp hP |>.2.2.2.2.1
  have hf := (degree_gate_allowed_word_snoc T D e none σ (edge x t)).mp hQ |>.2.2.2.2.1
  have hFaceL := off_thin_positive_port_parent_face σ x s hg
  have hFaceR := off_thin_positive_port_parent_face σ x t hf
  have hIn : faceVerts σ⊆B := by
    unfold B P Q
    rw [off_thin_snoc_prefix_footprint]
    exact Finset.subset_union_right
  refine ⟨hLen,hPair,hP,hQ,hp,hq,hSt,?_,?_,hB,?_,?_,?_,?_⟩
  · unfold P
    rw [degree_gate_word_last_append]
    exact hFaceL
  · unfold Q
    rw [degree_gate_word_last_append]
    exact hFaceR
  · intro y hy
    have hMem : y∈({x,s,p}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy ⊢
      exact hy.imp_right Or.inl
    exact hIn (hFaceL.symm ▸ hMem)
  · intro y hy
    have hMem : y∈({x,t,q}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy ⊢
      exact hy.imp_right Or.inl
    exact hIn (hFaceR.symm ▸ hMem)
  · exact hIn (by rw [hFaceL]; simp [p])
  · exact hIn (by rw [hFaceR]; simp [q])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
