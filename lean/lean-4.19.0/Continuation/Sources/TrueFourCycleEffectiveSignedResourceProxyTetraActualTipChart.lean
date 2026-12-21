module

public import TrueFourCycleNativeTetraCanonicalCell
public import TrueFourCycleEffectiveSignedResourceProxyTripleCommon
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section

theorem effective_proxy_tetra_native_tip_member
    {n : ℕ} {T : Offer} {g : Graph} {first : Edge} {a b c z : Fin n}
    (hV : faceVerts T={a.val,b.val,c.val})
    (h : (OwnedMarkedCore.tetra z.val).valid T g first) :
    z∈effectiveProxyTripleTips n g a b c := by
  have hb (x : ℕ) (hx : x∈faceVerts T) : x≠z.val := by
    intro H
    exact h.1 (H ▸ hx)
  have hA : a.val∈faceVerts T := by simp [hV]
  have hB : b.val∈faceVerts T := by simp [hV]
  have hC : c.val∈faceVerts T := by simp [hV]
  have hE (x : ℕ) (hx : x∈faceVerts T) : canonicalEdge x z.val∈g := by
    have he : canonicalEdge x z.val∈tetraNamedSeed (insert z.val (faceVerts T)) := by
      by_cases hlt : x<z.val
      · have hle : x≤z.val := hlt.le
        exact mem_tetraNamedSeed.mpr (by
          simpa [canonicalEdge,hlt,hle] using
            (show x∈insert z.val (faceVerts T) ∧ z.val∈insert z.val (faceVerts T) ∧ x<z.val from
              ⟨Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _,hlt⟩))
      · have hr : z.val<x := lt_of_le_of_ne (le_of_not_gt hlt) (hb x hx).symm
        exact mem_tetraNamedSeed.mpr (by
          simpa [canonicalEdge,hr,hr.le,not_le.mpr hr] using
            (show z.val∈insert z.val (faceVerts T) ∧ x∈insert z.val (faceVerts T) ∧ z.val<x from
              ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hx,hr⟩))
    rw [←h.2] at he
    exact List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have hn (x : Fin n) (hx : x.val∈faceVerts T) : z≠x :=
    fun e=>hb x.val hx (congrArg Fin.val e).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn a hA,hn b hB,hn c hC,hE _ hA,hE _ hB,hE _ hC⟩

theorem effective_proxy_tetra_native_valid_tips_card
    {n r : ℕ} {T : Offer} {g : Graph} {first : Edge} {a b c : Fin n}
    (hV : faceVerts T={a.val,b.val,c.val}) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : ¬degreeGateTripleLarge n r g) :
    (Finset.univ.filter (fun z : Fin n=>(OwnedMarkedCore.tetra z.val).valid T g first)).card<r := by
  have H : Finset.univ.filter (fun z : Fin n=>(OwnedMarkedCore.tetra z.val).valid T g first)
      ⊆effectiveProxyTripleTips n g a b c :=
    fun z hz=>effective_proxy_tetra_native_tip_member hV (Finset.mem_filter.mp hz).2
  exact (Finset.card_le_card H).trans_lt (effective_proxy_no_triple_large_tips n r g a b c hab hac hbc h)

#print axioms effective_proxy_tetra_native_valid_tips_card
end
end JSP960.TrueFourCycle

