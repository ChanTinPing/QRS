module

-- Unverified source: exact proxy gate history on matched cyclic siblings.
public import TrueFourCycleRawProxyNativeReferenceRows
@[expose] public section

/-! The output source keeps its named swap. The product of the two
other physical resource coordinates admits either cyclic order,
because their unordered set is the actual catalog deletion of the
output edge from that face. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Finset
open scoped Classical BigOperators Interval
noncomputable section

theorem raw_proxy_cyclic_three_labels (i k : Fin 3) :
    k=i ∨ k=nativeNeutralRootPerm i ∨ k=nativeNeutralRootPerm.symm i := by
  fin_cases i <;> fin_cases k <;> decide

theorem raw_proxy_cyclic_ne (i : Fin 3) :
    nativeNeutralRootPerm i≠i ∧ nativeNeutralRootPerm.symm i≠i ∧
      nativeNeutralRootPerm i≠nativeNeutralRootPerm.symm i := by
  fin_cases i <;> decide

theorem raw_proxy_physical_role_mem_row (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (j : CutFace S) (i : Fin 3) :
    j ∈ (physicalCatalog G S hS).offers (rawProxyPhysicalIncidence G S hS j i) :=
  (mem_physicalCatalog _ _ _ _ _).mpr (nativeOrderedTriangleRoot j.val i).property

theorem raw_proxy_cyclic_sibling_product (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (j : CutFace S) (O : CutEdge G→ℝ) (i : Fin 3) :
    let Γ := physicalCatalog G S hS
    let f := rawProxyPhysicalIncidence G S hS j
    O (Γ.left (f i) j)*O (Γ.right (f i) j)=
      O (f (nativeNeutralRootPerm i))*O (f (nativeNeutralRootPerm.symm i)) := by
  intro Γ f
  have hi : f i ∈ physicalFace G S hS j :=
    (mem_physicalFace _ _ _ _ _).mpr (nativeOrderedTriangleRoot j.val i).property
  have hPair : (physicalFace G S hS j).erase (f i)=
      {f (nativeNeutralRootPerm i),f (nativeNeutralRootPerm.symm i)} := by
    have inj := raw_proxy_physical_incidence_injective G S hS j
    have hf (k : Fin 3) : f k ∈ physicalFace G S hS j :=
      (mem_physicalFace _ _ _ _ _).mpr (nativeOrderedTriangleRoot j.val k).property
    ext e
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨he,hMem⟩
      have he' := mem_faceEdges.mp ((mem_physicalFace _ _ _ _ _).mp hMem)
      obtain ⟨k,hk⟩ := (raw_proxy_physical_incidence_iff G S hS e j).mp he'
      change f k=e at hk
      rcases raw_proxy_cyclic_three_labels i k with rfl|rfl|rfl
      · exact False.elim (he hk.symm)
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    · rintro (rfl|rfl)
      · exact ⟨fun h=>(raw_proxy_cyclic_ne i).1 (inj h),hf _⟩
      · exact ⟨fun h=>(raw_proxy_cyclic_ne i).2.1 (inj h),hf _⟩
  have hCut := cutCatalog_children S.attach (physicalFace G S hS) (physicalFace_card G S hS) (f i) j hi
  change (physicalFace G S hS j).erase (f i)={Γ.left (f i) j,Γ.right (f i) j} ∧ _ at hCut
  have hCyc : f (nativeNeutralRootPerm i)≠f (nativeNeutralRootPerm.symm i) :=
    fun H=>(raw_proxy_cyclic_ne i).2.2 ((raw_proxy_physical_incidence_injective G S hS j) H)
  calc
    _ = ∏ a∈(physicalFace G S hS j).erase (f i),O a := by
      have hNe : Γ.left (f i) j ≠ Γ.right (f i) j := hCut.2
      rw [hCut.1,Finset.prod_insert (fun h=>hNe (Finset.mem_singleton.mp h)),Finset.prod_singleton]
    _ = _ := by rw [hPair,Finset.prod_insert (by simpa using hCyc),Finset.prod_singleton]

/-- Discharge the Boolean history mask on its generic incidence before
specializing to a physical graph carrier. -/
private theorem raw_proxy_ref_history_on_incidence {E T : Type*} [Fintype E] [Fintype T]
    (row : E → Finset T) (l r : E → T → E) (P K Ψ C : ℝ → E → T → ℝ)
    (x : ℝ → RawProxyRectangleState E T) (t : ℝ) (e : E) (q : T)
    (he : q ∈ row e)
    (h : HasDerivAt x (rawProxyRefMaskedField row l r P K Ψ C t (x t)) t) :
    let O := rawProxyRefOrdinaryOmitted P K t (x t)
    HasDerivAt (fun u => (x u).2 e q) (O (l e q) q * O (r e q) q) t := by
  intro O
  have h' := (raw_proxy_ref_equation_slots row l r P K Ψ C x t h).2 e q
  simpa only [ite_eq_left he] using h'

set_option maxHeartbeats 600000 in
theorem native_raw_proxy_reference_history_integral (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) (j : RawProxyFace n h) (i : Fin 3)
    (h0 : x 0=(fun _=>1,fun _ _=>0))
    (hX : ContinuousOn x (Icc (0:ℝ) 1))
    (hO : ∀ a k,ContinuousOn (fun t=>rawProxyRefO n h x t a k) (Icc (0:ℝ) 1))
    (hD : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (rawProxyRefField n h t (x t)) t)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let f := rawProxyRefIncidence n h j
    (x t).2 (f i) j = ∫ s in (0:ℝ)..t,
      rawProxyRefO n h x s (f (nativeNeutralRootPerm i)) j*
      rawProxyRefO n h x s (f (nativeNeutralRootPerm.symm i)) j := by
  intro f
  let A (s : ℝ) := (x s).2 (f i) j
  let B (s : ℝ) := rawProxyRefO n h x s (f (nativeNeutralRootPerm i)) j*
    rawProxyRefO n h x s (f (nativeNeutralRootPerm.symm i)) j
  have hAc : ContinuousOn A (Icc (0:ℝ) 1) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply (f i)).comp_continuousOn hX.snd)
  have hBc : ContinuousOn B (Icc (0:ℝ) 1) :=
    (hO (f (nativeNeutralRootPerm i)) j).mul (hO (f (nativeNeutralRootPerm.symm i)) j)
  have hA₀ : A 0=0 := by unfold A; rw [h0]
  have hDeriv (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivAt A (B s) s := by
    let Γ := rawProxyRefCatalog n h
    let O := rawProxyRefO n h x s
    have hRow : j∈Γ.offers (f i) := raw_proxy_physical_role_mem_row _ _ _ _ _
    let Ω := rawProxyRefOrdinaryOmitted (rawProxyRefMixedPrimitive (rawProxyRefΨ n h))
      (rawProxyRefNeutralPrimitive (rawProxyRefC n h)) s (x s)
    have hΩ : Ω = O := rfl
    have hd' := raw_proxy_ref_history_on_incidence Γ.offers Γ.left Γ.right
      (rawProxyRefMixedPrimitive (rawProxyRefΨ n h)) (rawProxyRefNeutralPrimitive (rawProxyRefC n h))
      (fun t=>rawProxyRefΨ n h t t) (rawProxyRefC n h) x s (f i) j hRow (hD s hs)
    change HasDerivAt A (Ω (Γ.left (f i) j) j * Ω (Γ.right (f i) j) j) s at hd'
    rw [hΩ] at hd'
    have hS : O (Γ.left (f i) j) j*O (Γ.right (f i) j) j=B s :=
      raw_proxy_cyclic_sibling_product (rawProxyHost n h) (rawProxyFaces n h)
        (raw_proxy_faces_eligible n h) j (fun a=>O a j) i
    rw [hS] at hd'
    exact hd'
  exact raw_proxy_reference_physical_history_integral ht hAc hBc hA₀ hDeriv

#print axioms native_raw_proxy_reference_history_integral
end
end JSP960.TrueFourCycle
