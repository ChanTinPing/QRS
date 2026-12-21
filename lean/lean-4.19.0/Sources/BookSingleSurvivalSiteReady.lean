module

public import BookPrivateCavityPairCalibration
@[expose] public section

/-! # Physical cavity inputs on the selected single-book witness sites -/
namespace JSP960.BookSingleSurvival.SiteReady

open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity
open Catalog Eager Replay PriorCompetition SeedAndAncestors PathLayout
open LayoutDegrees LayoutCoverage PreparedWitness PreparedCalibration
open scoped ENNReal

universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

/-- Every actual path slot names a genuine host candidate in a regular
physical call. Distinct surviving resources are not extra hypotheses. -/
theorem valid_slot (hw : ∀ a ∈ os, Eligible g a)
    {get : Address Root g os L → ℝ} {fuel : Nat}
    {c : Call Root g os L} {t : ℝ} {p : List (OfferType os)}
    (hr : Regular (physicalCall c)) (h : pathConditions get fuel c t p)
    (i : Fin p.length) :
    (addressAt c p i) ∈ Catalog.catalog (addressAt c p i).1 ∧
      Regular (physicalCall (addressAt c p i).1) := by
  induction p generalizing c t fuel with
  | nil => exact (Nat.not_lt_zero i.val i.isLt).elim
  | cons a p ih =>
    cases fuel with
    | zero => exact False.elim h
    | succ j =>
      obtain ⟨i,hi⟩ := i
      cases i with
      | zero =>
        change (c,a) ∈ Catalog.catalog c ∧ Regular (physicalCall c)
        exact ⟨h.1.1,hr⟩
      | succ i =>
        exact ih (next_regular hw hr h.1.1) h.2 ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem nonempty_follow_parent (c : Call Root g os L) (p : List (OfferType os))
    (hn : p ≠ []) :
    ∃ a, (follow c p).parent = some a := by
  induction p using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton a b ih =>
    rw [follow,List.foldl_append]
    exact ⟨b,rfl⟩

theorem nonroot_slot_parent (r : Root) (focus : Finset (HostEdge g))
    (p : List (OfferType os)) (i : Fin p.length)
    (hn : rootSite (addressAt (rootCall (L:=L) r focus) p i).1 = false) :
    ∃ a, (addressAt (rootCall (L:=L) r focus) p i).1.parent = some a := by
  apply nonempty_follow_parent
  intro hnil
  have hw : (addressAt (rootCall (L:=L) r focus) p i).1.history.back = [] := by
    change (follow (rootCall (L:=L) r focus) (p.take i.1)).history.back = []
    rw [hnil]
    rfl
  rw [(rootSite_spec _).mpr hw] at hn
  contradiction

theorem paired_from_regular (c : Call Root g os L) (p : CutFace os.toFinset)
    (hp : c.parent = some p) (hr : Regular (physicalCall c)) :
    supportedFocus c ∧ ∃ e f : CutEdge g, e ≠ f ∧ c.focus = {e,f} := by
  rcases hr with ⟨h, _⟩ | ⟨T,hT,hSub,hCard⟩
  · simp [physicalCall,hp] at h
  · have hEq : T = p.1 := by simpa [physicalCall,hp] using hT.symm
    subst T
    refine ⟨?_, Finset.card_eq_two.mp ?_⟩
    · rw [supportedFocus,hp]
      intro e he
      exact hSub ((physicalFocus_mem_iff c e).mpr he)
    · simpa [physicalCall,physicalFocus] using hCard

theorem layout_slots (hw : ∀ a ∈ os, Eligible g a)
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    {get : Address Root g os L → ℝ} {fuel : Nat} {t : ℝ}
    (hR : Regular (physicalCall (rootCall (L:=L) X.r (focus X.r) (os:=os))))
    (hS : Regular (physicalCall (rootCall (L:=L) X.s (focus X.s) (os:=os))))
    (hL : pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left))
    (hW : pathConditions get fuel (rootCall X.s (focus X.s)) t (X.stem++X.right))
    (i : Ind X) :
    X.clock focus i ∈ Catalog.catalog (X.clock focus i).1 ∧
       (rootSite (X.clock focus i).1 = false → ∃ p,
         (X.clock focus i).1.parent = some p ∧ supportedFocus (X.clock focus i).1 ∧
         ∃ e f : CutEdge g, e ≠ f ∧ (X.clock focus i).1.focus = {e,f}) := by
  rcases Layout.clock_on_path X focus i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj]
    have hv := valid_slot hw hR hL j
    refine ⟨hv.1, fun hn => ?_⟩
    obtain ⟨p,hp⟩ := nonroot_slot_parent _ _ _ _ hn
    exact ⟨p,hp,paired_from_regular _ _ hp hv.2⟩
  · rw [hj]
    have hv := valid_slot hw hS hW j
    refine ⟨hv.1, fun hn => ?_⟩
    obtain ⟨p,hp⟩ := nonroot_slot_parent _ _ _ _ hn
    exact ⟨p,hp,paired_from_regular _ _ hp hv.2⟩

/-- Physical cavity bounds give the site's exact calibration, in its
actual scanner fuel; no probability of a hypothetical site is used. -/
theorem actual_site_calibration [Fintype Root] [DecidableEq Root]
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    {get : Address Root g os L → ℝ} {fuel : Nat} {t : ℝ} (hCap : fuel ≤ L+1)
    (hR : Regular (physicalCall (rootCall (L:=L) X.r (focus X.r) (os:=os))))
    (hS : Regular (physicalCall (rootCall (L:=L) X.s (focus X.s) (os:=os))))
    (hL : pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left))
    (hW : pathConditions get fuel (rootCall X.s (focus X.s)) t (X.stem++X.right))
    (C : BookPrivateCavity.Catalog (E := CutEdge g) (T := CutFace os.toFinset))
    (hC : C = physicalCatalog g os.toFinset hw)
    (M : C(ClockWindow, (CutEdge g × CutFace os.toFinset) → ℝ))
    (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {D α B γ : ℝ} (hD : 0 < D) (hα : α < 1) (hB₀ : 0 ≤ B)
    (hB : ∀ e, (C.offers e).card ≤ B)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (hγ : 0 ≤ γ) (hγsq : γ^2 ≤ (9:ℝ)/8)
    (hdepth : ∀ c ∈ sites X focus, rootSite c = false →
      let E := depthEnvelope B (childFuel c fuel + 1)
      Real.exp α/(1-α) + B*E / benchmark D 1 ≤ γ ∧ α + E ≤ 1/4) :
    SiteCalibrated X focus D fuel := by
  classical
  have hw' : ∀ a ∈ os, Eligible g a := fun a ha => hw a (List.mem_toFinset.mpr ha)
  have hv := layout_slots hw' X focus hR hS hL hW
  intro c hc hr s hs
  have hd := hdepth c hc hr
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
  obtain ⟨p,hp,hSup,e,f,hne,hF⟩ := (hv i).2 (hi ▸ hr)
  have hp' : c.parent = some p := hi ▸ hp
  have hSup' : supportedFocus c := hi ▸ hSup
  have hF' : c.focus = {e,f} := hi ▸ hF
  have hfuel := childFuel_cap c fuel hCap
  refine ⟨physical_pair_calibrated hw c e f p hne hF' hp' hSup'
    (childFuel c fuel + 1) (Or.inr (by simpa using hfuel)) C hC M hM hV hchild
    hD hα hB₀ hB hwin hγ hγsq hd.1 hs, ?_⟩
  intro o ho
  obtain ⟨ho',j,heq⟩ := (mem_selectedAt X focus c o).mp ho
  have hLegal : o ∈ Catalog.catalog c := by
    simpa only [heq,ho'] using (hv j).1
  obtain ⟨oc,a⟩ := o
  change oc = c at ho'
  subst oc
  obtain ⟨v,hv',ha⟩ := (candidate_exact_union hw c a).mp hLegal
  exact physical_fail_calibrated hw c v a hSup' hv' ha (childFuel c fuel) hfuel
    C hC M hM hV hD hB₀ hB hwin hd.2 hs

end
end JSP960.BookSingleSurvival.SiteReady

