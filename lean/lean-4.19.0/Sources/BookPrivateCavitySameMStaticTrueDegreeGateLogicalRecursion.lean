module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordRootClock
public import BookPrivateCavitySameMStaticTrueDegreeGateBranchPartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateWordChild (e : Edge) (t : Offer) (r : Edge)
    (A : List DegreeGateWordOffer) (G : Finset DegreeGateWord) : Prop :=
  let H : DegreeGateWord := [(t,r)]
  H∈degreeGateWordScan e
    (A.filter fun q=>decide (List.IsPrefix H q.1))
    (G.filter fun w=>List.IsPrefix H w)

theorem degree_gate_wordscan_no_strike_protected (e : Edge) (r : DegreeGateWord)
    (A : List DegreeGateWordOffer) (G : Finset DegreeGateWord) (hG : r∈G)
    (hA : ∀ t∈A,r∉degreeGateOfferWordProfile e t.1 t.2) :
    r∈degreeGateWordScan e A G :=
  (degree_gate_wordscan_no_strike e r A G hG).mpr
    ((degree_gate_wordscan_no_strike_iff_slots e r A G).mpr (fun _ t ht h=>hA t (List.mem_of_getElem? ht) h.1))

theorem degree_gate_word_root_disabled (e : Edge) (A : List DegreeGateWordOffer) (G : Finset DegreeGateWord)
    (hG : []∈G) :
    []∈degreeGateWordScan e (A.filter (degreeGateWordEnabled e [])) G :=
  degree_gate_wordscan_no_strike_protected e [] _ G hG (fun t ht=>by
    simpa only [degreeGateWordEnabled,decide_eq_true_eq] using (List.mem_filter.mp ht).2)

theorem degree_gate_word_root_child_of_deleted (e : Edge) (t : Offer) (A : List DegreeGateWordOffer)
    (G : Finset DegreeGateWord) (hG : []∈G) :
    degreeGateOfferWordProfile e [] t⊆degreeGateWordScan e (A.filter (degreeGateWordEnabled e [])) G ↔
      ∀ r∈degreeGateFirstChildren e t,degreeGateWordChild e t r A G := by
  let B := A.filter (degreeGateWordEnabled e [])
  have hBR : ([],t)∉B := by
    intro h
    have hv := (List.mem_filter.mp h).2
    simp [degreeGateWordEnabled,degreeGateOfferWordProfile] at hv
  have hEq (r : Edge) : [(t,r)]∈degreeGateWordScan e B G ↔ degreeGateWordChild e t r A G := by
    let H : DegreeGateWord := [(t,r)]
    have hSlice (w : DegreeGateWord) (hw : H.IsPrefix w) : w∈G ↔ w∈G.filter (fun v=>H.IsPrefix v) := by
      simp [hw]
    have hrEq := degree_gate_wordscan_child_component e [] t r B hBR G
      (G.filter fun w=>H.IsPrefix w) hSlice H (@List.prefix_rfl _ H)
    unfold degreeGateWordChild
    change _ ↔ H ∈ degreeGateWordScan e (A.filter fun q=>decide (H.IsPrefix q.1)) _
    rw [hrEq]
    change H∈degreeGateWordScan e (B.filter fun q=>decide (H.IsPrefix q.1)) _ ↔ _
    have hList : B.filter (fun q=>decide (H.IsPrefix q.1)) =
        A.filter (fun q=>decide (H.IsPrefix q.1)) := by
      dsimp only [B]
      rw [List.filter_filter]
      apply List.filter_congr
      intro q _
      by_cases hp : H.IsPrefix q.1
      · have hh : q.1≠[] := fun he=>by simp [he,H] at hp
        simp [degreeGateWordEnabled,degree_gate_profile_root_iff,hp,hh]
      · simp [hp]
    rw [hList]
  change degreeGateOfferWordProfile e [] t⊆degreeGateWordScan e B G ↔ _
  have hRoot := degree_gate_word_root_disabled e A G hG
  have hProfile : degreeGateOfferWordProfile e [] t =
      insert [] ((degreeGateFirstChildren e t).image (fun r=>[(t,r)])) := by
    simp [degreeGateOfferWordProfile,degreeGateFirstChildren,degreeGateWordEnd]
  rw [hProfile]
  constructor
  · intro H r hr
    exact (hEq r).mp (H (mem_insert_of_mem (mem_image_of_mem _ hr)))
  · intro H w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hRoot
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
      exact (hEq r).mpr (H r hr)

theorem degree_gate_logical_node_chronological (e : Edge) (A : List DegreeGateWordOffer)
    (G : Finset DegreeGateWord) (hG : []∈G) :
    []∈degreeGateWordScan e A G ↔
      ∀ k t, A[k]?=some ([],t) → ¬∀ r∈degreeGateFirstChildren e t,
        degreeGateWordChild e t r (A.take k) G := by
  rw [degree_gate_wordscan_no_strike e [] A G hG,degree_gate_wordscan_no_strike_iff_slots]
  constructor
  · intro H k t ht hh
    exact H k ([],t) ht ⟨(degree_gate_profile_root_iff e ([],t)).mpr rfl,
      (degree_gate_word_root_child_of_deleted e t (A.take k) G hG).mpr hh⟩
  · intro H k t ht hh
    have hT : t.1=[] := (degree_gate_profile_root_iff e t).mp hh.1
    obtain ⟨q,t⟩ := t
    change q=[] at hT
    subst q
    exact H k t ht ((degree_gate_word_root_child_of_deleted e t (A.take k) G hG).mp hh.2)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
