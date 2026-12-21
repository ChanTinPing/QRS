module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalCatalog
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateAttenuated (e : Edge) (t τ : Offer) : Prop :=
  t≠τ ∧ ∃ g∈t.edges, g≠e ∧ g∈τ.edges

def degreeGateAttenuation (a : ℝ) (e : Edge) (t τ : Offer) : ℝ :=
  if degreeGateAttenuated e t τ then 1-a else 1

theorem degree_gate_affected_unique_child (t τ : Offer) (hNe : t≠τ)
    (g j : Edge) (hg : g∈t.edges) (hj : j∈t.edges) (hgτ : g∈τ.edges) (hjτ : j∈τ.edges) :
    g=j := by
  by_contra h
  exact hNe (offer_eq_of_two_edges h hg hj hgτ hjτ)

theorem degree_gate_two_child_atoms (a : ℝ) (t τ : Offer) (e g j : Edge)
    (ht : t.edges=[e,g,j] ∨ t.edges=[e,j,g] ∨ t.edges=[g,e,j] ∨
      t.edges=[g,j,e] ∨ t.edges=[j,e,g] ∨ t.edges=[j,g,e])
    (heg : e≠g) (hej : e≠j) (hgj : g≠j) :
    (if t≠τ ∧ g∈τ.edges then 1-a else 1)*(if t≠τ ∧ j∈τ.edges then 1-a else 1) =
      degreeGateAttenuation a e t τ := by
  have hChild (x : Edge) : x∈t.edges ∧ x≠e ↔ x=g ∨ x=j := by
    rcases ht with h|h|h|h|h|h <;>
      simp only [h,List.mem_cons,List.not_mem_nil,or_false] <;>
      constructor <;> intro H <;> rcases H with H|H <;>
      simp_all [ne_comm] <;> tauto
  have hG : g∈t.edges := (hChild g).mpr (Or.inl rfl) |>.1
  have hJ : j∈t.edges := (hChild j).mpr (Or.inr rfl) |>.1
  have hI : degreeGateAttenuated e t τ ↔ t≠τ ∧ (g∈τ.edges ∨ j∈τ.edges) := by
    constructor
    · rintro ⟨hNe,x,hx,hxE,hxτ⟩
      rcases (hChild x).mp ⟨hx,hxE⟩ with rfl|rfl
      · exact ⟨hNe,Or.inl hxτ⟩
      · exact ⟨hNe,Or.inr hxτ⟩
    · rintro ⟨hNe,hg|hj⟩
      · exact ⟨hNe,g,hG,heg.symm,hg⟩
      · exact ⟨hNe,j,hJ,hej.symm,hj⟩
  by_cases hNe : t≠τ <;> by_cases hgτ : g∈τ.edges <;> by_cases hjτ : j∈τ.edges
  · exact False.elim (hgj (degree_gate_affected_unique_child t τ hNe g j hG hJ hgτ hjτ))
  all_goals simp [degreeGateAttenuation,hI,hNe,hgτ,hjτ]

theorem degree_gate_attenuation_row_card (A : Finset Offer) (e : Edge) (τ : Offer) :
    (A.filter (fun t=>e∈t.edges ∧ degreeGateAttenuated e t τ)).card≤3 := by
  let R := A.filter (fun t=>e∈t.edges ∧ degreeGateAttenuated e t τ)
  have hChoose : ∀ t : {t // t∈R}, ∃ g∈t.val.edges,g≠e ∧ g∈τ.edges := fun t =>
    (mem_filter.mp t.property).2.2.2
  let f (t : {t // t∈R}) := (hChoose t).choose
  have hf (t : {t // t∈R}) : f t∈t.val.edges ∧ f t≠e ∧ f t∈τ.edges := (hChoose t).choose_spec
  let ff (t : {t // t∈R}) : {g // g∈τ.edges.toFinset} :=
    ⟨f t,List.mem_toFinset.mpr (hf t).2.2⟩
  have hInj : Function.Injective ff := by
    intro t q h
    have hF : f t=f q := congrArg Subtype.val h
    apply Subtype.ext
    exact offer_eq_of_two_edges (hf t).2.1.symm (mem_filter.mp t.2).2.1 (hf t).1
      (mem_filter.mp q.2).2.1 (hF.symm ▸ (hf q).1)
  have h := Fintype.card_le_of_injective ff hInj
  simpa only [Fintype.card_coe,degree_gate_offer_card,R] using h
theorem degree_gate_attenuation_column_card (A : Finset Offer) (e g j : Edge) (t : Offer)
    (hChild : ∀ x∈t.edges,x≠e→x=g ∨ x=j) (Δ : ℕ)
    (hg : (A.filter (fun q=>g∈q.edges)).card≤Δ)
    (hj : (A.filter (fun q=>j∈q.edges)).card≤Δ) :
    (A.filter (fun τ=>degreeGateAttenuated e t τ)).card≤2*Δ := by
  have hs : A.filter (fun τ=>degreeGateAttenuated e t τ) ⊆
      (A.filter (fun q=>g∈q.edges))∪(A.filter (fun q=>j∈q.edges)) := by
    intro τ hτ
    obtain ⟨hA,_,x,hx,hxe,hxτ⟩ := mem_filter.mp hτ
    rcases hChild x hx hxe with rfl|rfl
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA,hxτ⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA,hxτ⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
