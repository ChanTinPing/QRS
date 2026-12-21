module

public import TrueFourCycleNativeOldResetCalibration
@[expose] public section

/-! The occasional onward gates cut from a fresh retained row
are charged by their *first-row rejection factors*. They are
never removed from all descendants or made monotone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {B : ℕ}

omit [Fintype Root] in
set_option maxHeartbeats 2100000 in
theorem actual_physical_child_pair_from_supported_row
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (a : Address Root g os B) (ha : a∈catalog c) :
    ∃ e f : CutEdge g,e≠f ∧ (nextCall a).focus={e,f} ∧
      (nextCall a).parent=some a.2 ∧ e.val∈faceEdges a.2.val ∧ f.val∈faceEdges a.2.val := by
  classical
  have hId := (catalog_mem.mp ha).1
  rcases a with ⟨q,T⟩
  change q=c at hId
  subst q
  obtain ⟨e,he,hT⟩ := (candidate_exact_union hw c T).mp ha
  let C := physicalCatalog g os.toFinset hw
  let f := C.left e T
  let j := C.right e T
  have hTab : T∈C.offers e := (mem_physicalCatalog g os.toFinset hw T e).mpr
    ((in_hostPrivateOffers hw c e T).mp hT).2
  have hMem : e∈physicalFace g os.toFinset hw T :=
    (mem_physicalFace g os.toFinset hw T e).mpr ((mem_physicalCatalog g os.toFinset hw T e).mp hTab)
  have hDistinct := (cutCatalog_children os.toFinset.attach (physicalFace g os.toFinset hw)
    (physicalFace_card g os.toFinset hw) e T hMem).2
  have hNext := eager_child_focus hw c hSup e he T hT
  obtain ⟨hf,hj⟩ := cutCatalog_incidence os.toFinset.attach (physicalFace g os.toFinset hw)
    (physicalFace_card g os.toFinset hw) e T hTab
  exact ⟨f,j,hDistinct,hNext,rfl,(mem_physicalCatalog g os.toFinset hw T f).mp hf,
    (mem_physicalCatalog g os.toFinset hw T j).mp hj⟩

theorem actual_paired_mass_from_omitted_bounds
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (e f : CutEdge g) (p : OfferType os)
    (hne : e≠f) (hF : c.focus={e,f}) (hP : c.parent=some p)
    (he : e.val∈faceEdges p.val) (hf : f.val∈faceEdges p.val)
    (n : ℕ) (hCap : n=0∨c.history.back.length+(n-1)≤B)
    {D β t : ℝ} (hD : 0≤D) (hβ : 0≤β) (ht : t∈Icc (0:ℝ) 1)
    (hAll : let C := physicalCatalog g os.toFinset hw
      ∀ e p,p∈C.offers e→C.omit (C.depthHit n) e p t≤β*benchmark D t) :
    callMass c n t≤ENNReal.ofReal (β^2)*weightENN D t := by
  let C := physicalCatalog g os.toFinset hw
  have hCalc := physical_pair_omit_exact_at_actual_child hw c e f p hne hF hP he hf n hCap ht
  have hE := hAll e p ((mem_physicalCatalog g os.toFinset hw p e).mpr he)
  have hF' := hAll f p ((mem_physicalCatalog g os.toFinset hw p f).mpr hf)
  have hReal : (callMass c n t).toReal≤β^2*weight D t := by
    rw [hCalc]
    refine (mul_le_mul hE hF' (bounded_finite_omit C n f p ht)
      (mul_nonneg hβ (benchmark_pos hD ht.1).le)).trans_eq ?_
    rw [weight,←benchmark_sq hD ht.1]
    ring
  have hTop : callMass c n t≠⊤ := measure_ne_top _ _
  rw [←ENNReal.ofReal_toReal hTop,weightENN,←ENNReal.ofReal_mul (sq_nonneg β)]
  exact ENNReal.ofReal_le_ofReal hReal

set_option maxHeartbeats 2300000 in
theorem actual_fresh_paired_row_with_bounded_omissions
    {J : Type*} [Fintype J]
    (hw : ∀ T∈os.toFinset,Eligible g T) (c : Call Root g os B)
    (e f : CutEdge g) (p : OfferType os) (hne : e≠f)
    (hF : c.focus={e,f}) (hP : c.parent=some p)
    (he : e.val∈faceEdges p.val) (hf : f.val∈faceEdges p.val)
    (k : ℕ) (hCap : c.history.back.length+k≤B)
    (terminal : J→List (OfferType os)) (s D β : ℝ)
    (hD : 0<D) (hβ : 0≤β) (hs : s∈Icc (0:ℝ) 1)
    (hCal : let C := physicalCatalog g os.toFinset hw
      ∀ n∈({k,k+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p t≤β*benchmark D t) :
    let w := 1-ENNReal.ofReal (β^2*paidWindowMass D s)
    (w^(Fintype.card J)*firstRowPassMass c (retainedSideCatalog (range terminal) c) k s).toReal≤
      β^2*weight D s := by
  classical
  intro w
  have hW₁ : w≤1 := tsub_le_self
  apply retained_physical_paired_row_weight_upper hw c e f p hne hF hP he hf k hCap
    terminal s hs w hW₁ _ hβ hD.le
    (hCal (k+1) (by simp) e p ((mem_physicalCatalog g os.toFinset hw p e).mpr he) s hs)
    (hCal (k+1) (by simp) f p ((mem_physicalCatalog g os.toFinset hw p f).mpr hf) s hs)
  intro a ha
  have ha' := List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
  have hId := (catalog_mem.mp ha').1
  have hCap' : a.1.history.back.length+k≤B := hId.symm ▸ hCap
  apply retained_removed_factor_lower a k hCap' s D (β^2) hD hs (sq_nonneg β)
  intro t ht
  have hSup : supportedFocus c := by
    simp only [supportedFocus,hP,hF,Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl)
    · exact he
    · exact hf
  obtain ⟨e',f',hne',hF',hP',he',hf'⟩ := actual_physical_child_pair_from_supported_row hw c hSup a ha'
  have hRoom : k=0∨(nextCall a).history.back.length+(k-1)≤B := by
    by_cases hZ : k=0
    · exact .inl hZ
    · right
      have hh : (nextCall a).history.back.length≤a.1.history.back.length+1 := by
        change ((a.2::a.1.history.back).take B).length≤_
        rw [List.length_take,List.length_cons]
        exact min_le_right _ _
      omega
  exact actual_paired_mass_from_omitted_bounds hw (nextCall a) e' f' a.2 hne' hF' hP' he' hf'
    k hRoom hD.le hβ ht (fun e p hp=>hCal k (by simp) e p hp t ht)

end
end JSP960.TrueFourCycle

