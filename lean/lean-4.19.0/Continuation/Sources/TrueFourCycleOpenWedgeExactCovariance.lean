module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeConnectedPhysicalBraces
@[expose] public section

/-! Adding a resource never used by the original roster commutes with
the physical scan, and supplies an exactly constant passive bit. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory
open scoped BigOperators Classical
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq

theorem scan_cons_unused_resource (d : Edge) (g : Graph) (ls : List Offer)
    (h : ∀ T∈ls,d∉T.edges) :
    scan (d::g) ls=(d::(scan g ls).1,(scan g ls).2) := by
  induction ls generalizing g with
  | nil => rfl
  | cons T ls ih =>
    have hT := h T List.mem_cons_self
    have hR (U : Offer) (hU : U∈ls) := h U (List.mem_cons_of_mem _ hU)
    have hEl : Eligible (d::g) T ↔ Eligible g T := by
      simp only [eligible_iff_edges]
      constructor
      · intro h' e he
        rcases List.mem_cons.mp (h' e he) with hh|hh
        · exact (hT (hh ▸ he)).elim
        · exact hh
      · intro h' e he
        exact List.mem_cons_of_mem _ (h' e he)
    have hErase (e : Edge) (he : e∈T.edges) (G : Graph) : (d::G).erase e=d::G.erase e := by
      apply List.erase_cons_tail
      intro hh
      have hEq : d=e := beq_iff_eq.mp hh
      exact hT (hEq.symm ▸ he)
    have hRm : removeOffer (d::g) T=d::removeOffer g T := by
      unfold removeOffer
      rw [hErase (T.a,T.b) (by simp [Offer.edges]),
        hErase (T.b,T.c) (by simp [Offer.edges]),
        hErase (T.a,T.c) (by simp [Offer.edges])]
    by_cases hE : Eligible g T
    · rw [scan,ite_eq_left (hEl.mpr hE),scan,ite_eq_left hE,hRm,ih _ hR]
    · rw [scan,ite_eq_right (fun hh=>hE (hEl.mp hh)),scan,ite_eq_right hE,ih _ hR]

theorem physical_root_cons_unused_eq {m : ℕ} {S : Finset Offer}
    (lab : Fin m≃S) (g : Graph) (d e : Edge) (hNo : ∀ T∈S,d∉T.edges)
    (he : e≠d) (t : ℝ) :
    physicalRootFunction lab (d::g) e t=physicalRootFunction lab g e t := by
  funext x
  unfold physicalRootFunction offSurvival
  rw [scan_cons_unused_resource]
  · simp only [List.mem_cons,he,false_or]
  · intro T hT
    exact hNo T (Finset.mem_toList.mp ((mem_openedOrder _ _ _ _).mp hT).1)

theorem physical_root_cons_unused_one {m : ℕ} {S : Finset Offer}
    (lab : Fin m≃S) (g : Graph) (d : Edge) (hNo : ∀ T∈S,d∉T.edges) (t : ℝ) :
    physicalRootFunction lab (d::g) d t=fun _=>1 := by
  funext x
  unfold physicalRootFunction offSurvival
  rw [scan_cons_unused_resource]
  · simp [pind]
  · intro T hT
    exact hNo T (Finset.mem_toList.mp ((mem_openedOrder _ _ _ _).mp hT).1)

theorem root_cov_eq_physical_passive_dummy_braces {m : ℕ} {os : List Offer}
    (lab : Fin m≃OfferType os) (g : Graph) (a b d : Edge)
    (ha : a≠d) (hb : b≠d) (hNo : ∀ T∈os.toFinset,d∉T.edges)
    (t₁ t₂ t₃ : ℝ) :
    let e : Fin 3→Edge := ![a,b,d]
    let t : Fin 3→ℝ := ![t₁,t₂,t₃]
    let F (i : Fin 3) := physicalRootFunction lab (d::g) (e i) (t i)
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    rootCov clockMeasure (physicalRootFunction lab g a t₁) (physicalRootFunction lab g b t₂)=
      (1/2:ℝ)*∑ i : Fin m,∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape lab x) ∂ν := by
  classical
  intro e t F ν
  have hA : F 0=physicalRootFunction lab g a t₁ := physical_root_cons_unused_eq lab g d a hNo ha t₁
  have hB : F 1=physicalRootFunction lab g b t₂ := physical_root_cons_unused_eq lab g d b hNo hb t₂
  have hD : F 2=fun _=>1 := physical_root_cons_unused_one lab g d hNo t₃
  have hConst : rootTripleConnected clockMeasure (F 0) (F 1) (F 2)=rootCov clockMeasure (F 0) (F 1) := by
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=Fin m) clockMeasure) := by
      unfold PriorityClockLaw.clockMeasure
      infer_instance
    rw [hD]
    simp [rootTripleConnected,rootCov,rootMean]
  have hZero (i : Fin m) :
      (∫ x,activePassiveBrace i (F 1) (F 2) (F 2) (braceTape lab x) ∂ν)=0 := by
    simp [hD,activePassiveBrace,pivotDiff]
  have hEq := rootTripleConnected_eq_two_physical_braces lab (d::g) e t
  change rootTripleConnected clockMeasure (F 0) (F 1) (F 2)=_ at hEq
  dsimp only [F,ν] at hZero
  simp only [hZero,mul_zero,add_zero] at hEq
  rw [←hA,←hB,←hConst,hEq]

end
end JSP960.TrueFourCycle
