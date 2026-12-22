module

-- Unverified source: exact true-minus-reference derivative on the actual accepted host.
public import TrueFourCycleRawProxyCatalogSlots
public import TrueFourCycleRawProxyNativeHistoryExact
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section

/-! The proxy fields select precisely the true output resource's
unique slot in its physical face. The same slot fixes the source and
neutral output orientations passed to the existing reference ODE. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set Finset MeasureTheory intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

/-- Literal rectangular root/history state, independent of construction of a solution. -/
abbrev RawProxyRectangleState (E T : Type*) := (E → ℝ) × (E → T → ℝ)

def rawProxyRefMixedPrimitive {E T : Type*} (Ψ : ℝ → ℝ → E → T → ℝ)
    (t : ℝ) (e : E) (q : T) : ℝ := ∫ s in (0 : ℝ)..t, Ψ t s e q

def rawProxyRefNeutralPrimitive {E T : Type*} (C : ℝ → E → T → ℝ)
    (t : ℝ) (e : E) (q : T) : ℝ := ∫ s in (0 : ℝ)..t, C s e q

def rawProxyRefOrdinaryOmitted {E T : Type*} (P K : ℝ → E → T → ℝ)
    (t : ℝ) (X : RawProxyRectangleState E T) (e : E) (q : T) : ℝ :=
  (X.1 e + P t e q) / (1 - X.2 e q - K t e q)

/-- Exact ordinary field with the physical incidence mask on its history slots.
No existence, uniqueness, or effective perturbative bound is used at this layer. -/
def rawProxyRefMaskedField {E T : Type*} (row : E → Finset T) (l r : E → T → E)
    (P K Ψ C : ℝ → E → T → ℝ) (t : ℝ) (X : RawProxyRectangleState E T) :
    RawProxyRectangleState E T :=
  let L := rawProxyRefOrdinaryOmitted P K t X
  (fun e => -(∑ q ∈ row e, (L e q * L (l e q) q * L (r e q) q + Ψ t e q + L e q * C t e q)),
   fun e q => if q ∈ row e then L (l e q) q * L (r e q) q else 0)

theorem raw_proxy_ref_equation_slots {E T : Type*} [Fintype E] [Fintype T]
    (row : E → Finset T) (l r : E → T → E)
    (P K Ψ C : ℝ → E → T → ℝ) (x : ℝ → RawProxyRectangleState E T) (t : ℝ)
    (h : HasDerivAt x (rawProxyRefMaskedField row l r P K Ψ C t (x t)) t) :
    let L := rawProxyRefOrdinaryOmitted P K t (x t)
    (∀ e, HasDerivAt (fun u => (x u).1 e)
      (-(∑ q ∈ row e, (L e q * L (l e q) q * L (r e q) q + Ψ t e q + L e q * C t e q))) t) ∧
    ∀ e q, HasDerivAt (fun u => (x u).2 e q)
      (if q ∈ row e then L (l e q) q * L (r e q) q else 0) t := by
  intro L
  let y := rawProxyRefMaskedField row l r P K Ψ C t (x t)
  have hf : HasDerivAt (fun u => (x u).1) y.1 t := by simpa [y] using h.hasFDerivAt.fst.hasDerivAt
  have hg : HasDerivAt (fun u => (x u).2) y.2 t := by simpa [y] using h.hasFDerivAt.snd.hasDerivAt
  exact ⟨fun e => (hasDerivAt_pi.mp hf) e, fun e q => (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hg) e)) q⟩


def rawProxyHost (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : Graph :=
  host (physicalCompleteGraph n) h

def rawProxyFaces (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : Finset Offer :=
  liveProposals (physicalCompleteOffers n) (rawProxyHost n h)

theorem raw_proxy_faces_eligible (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    ∀ j∈rawProxyFaces n h, Eligible (rawProxyHost n h) j :=
  fun _ hj=>(Finset.mem_filter.mp hj).2

abbrev RawProxyEdge (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) := CutEdge (rawProxyHost n h)
abbrev RawProxyFace (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) := CutFace (rawProxyFaces n h)
abbrev RawProxyState (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
  RawProxyRectangleState (RawProxyEdge n h) (RawProxyFace n h)

def rawProxyRefCatalog (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
  physicalCatalog (rawProxyHost n h) (rawProxyFaces n h) (raw_proxy_faces_eligible n h)

def rawProxyRefIncidence (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
  rawProxyPhysicalIncidence (rawProxyHost n h) (rawProxyFaces n h) (raw_proxy_faces_eligible n h)

def rawProxyRefRole (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (e : RawProxyEdge n h) (j : RawProxyFace n h) : Fin 3 :=
  rawProxyPhysicalRole (rawProxyHost n h) (rawProxyFaces n h) (raw_proxy_faces_eligible n h) e j

@[simp] theorem raw_proxy_ref_role_incidence (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (j : RawProxyFace n h) (i : Fin 3) :
    rawProxyRefRole n h (rawProxyRefIncidence n h j i) j=i :=
  raw_proxy_physical_role_own _ _ _ _ _

def rawProxyRefΨ (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (t s : ℝ) (e : RawProxyEdge n h) (j : RawProxyFace n h) : ℝ :=
  rawProxyNativeΨ n j.val (rawProxyRefRole n h e j) h t s

def rawProxyRefC (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (t : ℝ) (e : RawProxyEdge n h) (j : RawProxyFace n h) : ℝ :=
  rawProxyNativeC n j.val (rawProxyRefRole n h e j) h t

def rawProxyRefO (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) (t : ℝ) : RawProxyEdge n h→RawProxyFace n h→ℝ :=
  rawProxyRefOrdinaryOmitted (rawProxyRefMixedPrimitive (rawProxyRefΨ n h))
    (rawProxyRefNeutralPrimitive (rawProxyRefC n h)) t (x t)

def rawProxyRefField (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (t : ℝ) (x : RawProxyState n h) : RawProxyState n h :=
  let Γ := rawProxyRefCatalog n h
  rawProxyRefMaskedField Γ.offers Γ.left Γ.right
    (rawProxyRefMixedPrimitive (rawProxyRefΨ n h)) (rawProxyRefNeutralPrimitive (rawProxyRefC n h))
    (fun t=>rawProxyRefΨ n h t t) (rawProxyRefC n h) t x

theorem raw_proxy_row_subtract {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (f : T→Fin 3→I) (F₁ F₂ : T→Fin 3→ℝ) (a : I) :
    rawProxySlotRow f F₁ a-rawProxySlotRow f F₂ a=
      rawProxySlotRow f (fun j i=>F₁ j i-F₂ j i) a := by
  unfold rawProxySlotRow
  rw [Finset.sum_sub_distrib]

theorem native_raw_proxy_true_minus_ref_root (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) (hG : (rawProxyHost n h).Nodup)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hx : HasDerivAt x (rawProxyRefField n h t (x t)) t) :
    let f := rawProxyRefIncidence n h
    let L := fun (j : RawProxyFace n h) i=>rawProxyNativeL n j.val i h t
    let M := fun j i=>rawProxyRefO n h x t (f j i) j
    let E := fun (j : RawProxyFace n h) i=>nativeSourceOrderedEqualError n j.val (nativePhysicalRoleSwap i) t h
    ∀ a,HasDerivAt (fun s=>nativeRawProxyFull n h a.val s-(x s).1 a)
      (rawProxySlotRow f (fun j i=>-(rawProxyTriple L j-rawProxyTriple M j+
        E j i+rawProxyNativeC n j.val i h t*(L j i-M j i))) a) t := by
  intro f L M E a
  let Γ := rawProxyRefCatalog n h
  let O := rawProxyRefO n h x t
  let Ψ := rawProxyRefΨ n h t t
  let C := rawProxyRefC n h t
  let F₁ (j : RawProxyFace n h) (_ : Fin 3) :=
    -gateEligibilityMean ((rawProxyFaces n h).erase j.val) (rawProxyHost n h) j.val t
  let F₂ (j : RawProxyFace n h) (i : Fin 3) :=
    -(rawProxyTriple M j+Ψ (f j i) j+M j i*C (f j i) j)
  have hT : HasDerivAt (nativeRawProxyFull n h a.val) (rawProxySlotRow f F₁ a) t :=
    raw_proxy_physical_true_derivative (rawProxyHost n h) (rawProxyFaces n h)
      (raw_proxy_faces_eligible n h) hG a ht
  obtain ⟨hX,_⟩ := raw_proxy_ref_equation_slots Γ.offers Γ.left Γ.right
    (rawProxyRefMixedPrimitive (rawProxyRefΨ n h)) (rawProxyRefNeutralPrimitive (rawProxyRefC n h))
    (fun t=>rawProxyRefΨ n h t t) (rawProxyRefC n h) x t hx
  have hX' : ∀ a,HasDerivAt (fun u=>(x u).1 a)
      (-(∑ j∈Γ.offers a,(O a j*O (Γ.left a j) j*O (Γ.right a j) j+
        (Ψ a j+O a j*C a j)))) t := by
    intro a
    simpa only [O,rawProxyRefO,Ψ,C,add_assoc] using hX a
  have hP : HasDerivAt (fun s=>(x s).1 a) (rawProxySlotRow f F₂ a) t :=
    raw_proxy_physical_catalog_root_derivative (rawProxyHost n h) (rawProxyFaces n h)
      (raw_proxy_faces_eligible n h) (fun t=>(x t).1) O Ψ C hX' a
  have hDiff := hT.sub hP
  rw [raw_proxy_row_subtract] at hDiff
  have hF (j : RawProxyFace n h) (i : Fin 3) :
      F₁ j i-F₂ j i = -(rawProxyTriple L j-rawProxyTriple M j+
        E j i+rawProxyNativeC n j.val i h t*(L j i-M j i)) := by
    have hEq := native_raw_proxy_equal_gate_cells n j.val i h (Ioo_subset_Icc_self ht) hGood
      (raw_proxy_faces_eligible n h j.val j.property)
    dsimp only at hEq
    unfold F₁ F₂ rawProxyTriple Ψ C rawProxyRefΨ rawProxyRefC
    simp only [show f=rawProxyRefIncidence n h from rfl,raw_proxy_ref_role_incidence]
    change gateEligibilityMean ((rawProxyFaces n h).erase j.val) (rawProxyHost n h) j.val t =
      L j 0*L j 1*L j 2+rawProxyNativeΨ n j.val i h t t+L j i*rawProxyNativeC n j.val i h t+E j i at hEq
    rw [hEq]
    ring
  simp only [hF] at hDiff
  exact hDiff

#print axioms native_raw_proxy_true_minus_ref_root
end
end JSP960.TrueFourCycle
