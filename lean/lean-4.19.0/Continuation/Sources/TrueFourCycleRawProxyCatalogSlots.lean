module

-- Unverified source: convert the existing physical proxy's catalog equations to the raw slot ABI.
public import TrueFourCycleRawProxyNativeGateChart
@[expose] public section

/-! The effective reference is indexed by (host edge, face). The signed
actual comparison totals over (face, three positions). This bridge
identifies both coordinates, and preserves the common triangle loss
without assuming that the left/right child enumeration is cyclic. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Set Finset
open scoped Classical BigOperators
noncomputable section

def rawProxyPhysicalRole (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (a : CutEdge G) (j : CutFace S) : Fin 3 :=
  if he : ∃ i : Fin 3,rawProxyPhysicalIncidence G S hS j i=a then Classical.choose he else 0

theorem raw_proxy_physical_role_own (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (j : CutFace S) (i : Fin 3) :
    rawProxyPhysicalRole G S hS (rawProxyPhysicalIncidence G S hS j i) j = i := by
  unfold rawProxyPhysicalRole
  have h : ∃ k : Fin 3,rawProxyPhysicalIncidence G S hS j k=rawProxyPhysicalIncidence G S hS j i :=
    ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact raw_proxy_physical_incidence_injective G S hS j (Classical.choose_spec h)

theorem raw_proxy_physical_catalog_row (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (a : CutEdge G) (F : CutEdge G→CutFace S→ℝ) :
    let f := rawProxyPhysicalIncidence G S hS
    rawProxySlotRow f (fun j i=>F (f j i) j) a =
      ∑ j∈(physicalCatalog G S hS).offers a,F a j := by
  intro f
  unfold rawProxySlotRow
  refine Finset.sum_bij (fun z _=>z.1) ?_ ?_ ?_ ?_
  · intro z hz
    have he := (Finset.mem_filter.mp hz).2
    exact (mem_physicalCatalog G S hS z.1 a).mpr
      (mem_faceEdges.mpr ((raw_proxy_physical_incidence_iff G S hS a z.1).mpr ⟨z.2,he⟩))
  · rintro ⟨j,i⟩ hi ⟨k,l⟩ hl hjk
    change j=k at hjk
    subst k
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hl).2
    have h : i=l := raw_proxy_physical_incidence_injective G S hS j (h₁.trans h₂.symm)
    subst l
    rfl
  · intro j hj
    have h := mem_faceEdges.mp ((mem_physicalCatalog G S hS j a).mp hj)
    obtain ⟨i,hi⟩ := (raw_proxy_physical_incidence_iff G S hS a j).mp h
    exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  · intro z hz
    change F (f z.1 z.2) z.1 = F a z.1
    rw [(Finset.mem_filter.mp hz).2]

theorem raw_proxy_physical_face_product (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (O : CutEdge G→CutFace S→ℝ) (j : CutFace S) :
    (∏ a∈physicalFace G S hS j,O a j) =
      rawProxyTriple (fun q i=>O (rawProxyPhysicalIncidence G S hS q i) q) j := by
  let e : Fin 3 ↪ CutEdge G :=
    ⟨rawProxyPhysicalIncidence G S hS j,raw_proxy_physical_incidence_injective G S hS j⟩
  have hMap : physicalFace G S hS j=(Finset.univ : Finset (Fin 3)).map e := by
    ext a
    rw [mem_physicalFace,mem_faceEdges,raw_proxy_physical_incidence_iff G S hS a j]
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    rfl
  rw [hMap,Finset.prod_map,Fin.prod_univ_three]
  rfl

theorem raw_proxy_physical_catalog_root_derivative (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (x : ℝ→CutEdge G→ℝ)
    (O Ψ C₀ : CutEdge G→CutFace S→ℝ) {t : ℝ}
    (hDiff : let Γ := physicalCatalog G S hS
      ∀ a,HasDerivAt (fun s=>x s a)
        (-(∑ j∈Γ.offers a,(O a j*O (Γ.left a j) j*O (Γ.right a j) j+
          (Ψ a j+O a j*C₀ a j)))) t) :
    let f := rawProxyPhysicalIncidence G S hS
    let U := fun j i=>O (f j i) j
    ∀ a,HasDerivAt (fun s=>x s a)
      (rawProxySlotRow f (fun j i=>-(rawProxyTriple U j+Ψ (f j i) j+
        U j i*C₀ (f j i) j)) a) t := by
  intro f U a
  let Γ := physicalCatalog G S hS
  let F (a : CutEdge G) (j : CutFace S) :=
    -((∏ e∈physicalFace G S hS j,O e j)+Ψ a j+O a j*C₀ a j)
  have hSlot (j : CutFace S) (i : Fin 3) :
      -(rawProxyTriple U j+Ψ (f j i) j+U j i*C₀ (f j i) j)=F (f j i) j := by
    unfold F
    rw [raw_proxy_physical_face_product]
  simp_rw [hSlot]
  have hRow := raw_proxy_physical_catalog_row G S hS a F
  dsimp only at hRow
  rw [hRow,Finset.sum_neg_distrib]
  have hSum :
      (∑ j∈Γ.offers a,((∏ e∈physicalFace G S hS j,O e j)+Ψ a j+O a j*C₀ a j)) =
      ∑ j∈Γ.offers a,(O a j*O (Γ.left a j) j*O (Γ.right a j) j+
        (Ψ a j+O a j*C₀ a j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have ha := (mem_physicalFace G S hS j a).mpr ((mem_physicalCatalog G S hS j a).mp hj)
    have hCut := cutCatalog_children S.attach (physicalFace G S hS) (physicalFace_card G S hS) a j ha
    change (physicalFace G S hS j).erase a={Γ.left a j,Γ.right a j} ∧ Γ.left a j≠Γ.right a j at hCut
    rw [←mul_prod_erase _ _ ha,hCut.1,Finset.prod_insert (by simpa using hCut.2),Finset.prod_singleton]
    ring
  change HasDerivAt (fun s => x s a)
    (-(∑ j ∈ Γ.offers a, ((∏ e ∈ physicalFace G S hS j, O e j) + Ψ a j + O a j*C₀ a j))) t
  rw [hSum]
  exact hDiff a

#print axioms raw_proxy_physical_catalog_root_derivative
end
end JSP960.TrueFourCycle
