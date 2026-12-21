module

public import CriticalQueryTrueResidualSimplePathsCap
public import TerminalDegreePrivateAbortMass
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin LayoutDegrees
open CanonicalDefect Chronological SeedOrigin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {I : Type} {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

def p3PlanCalls (focus : Fin 3→Finset (HostEdge g)) : List (Call (Fin 3) g os L) :=
  List.ofFn (fun i : Fin 3=>rootCall (os:=os) (L:=L) i (focus i))

theorem p3_calls_deadline (focus : Fin 3→Finset (HostEdge g)) (t : ℝ) :
    (p3PlanCalls (os:=os) (L:=L) focus).map (fun c=>(c,t))=pathThreeRootPlan focus t := by
  simp [p3PlanCalls,pathThreeRootPlan,List.map_ofFn]

structure P3SeedReplayGeometry (z x : Fin n) (q : Fin n×Fin n)
    (focus : Fin 3→Finset (HostEdge g)) where
  seed : Finset Edge
  owner : Edge→Call (Fin 3) g os L
  canonical : ∀ e∈seed,e.1<e.2
  present : seed⊆g.toFinset
  seedEnds : ∀ e∈seed,e.1∈({z.val,x.val,q.1.val,q.2.val}:Finset ℕ) ∧
    e.2∈({z.val,x.val,q.1.val,q.2.val}:Finset ℕ)
  triangleFree : ∀ t : Offer,¬faceEdges t⊆seed
  induced : ∀ a∈({z.val,x.val,q.1.val,q.2.val}:Finset ℕ),
    ∀ b∈({z.val,x.val,q.1.val,q.2.val}:Finset ℕ),
      a≠b → edge a b∈g.toFinset → edge a b∈seed
  covered : ∀ a∈({z.val,x.val,q.1.val,q.2.val}:Finset ℕ),∃ e∈seed,a=e.1 ∨ a=e.2
  regular : ∀ i,Regular (physicalCall (rootCall (os:=os) (L:=L) i (focus i)))
  owned : ∀ i,∀ e∈(physicalCall (rootCall (os:=os) (L:=L) i (focus i))).focus,e∈seed ∧ owner e=rootCall (os:=os) (L:=L) i (focus i)
  anchors : ∀ i,∀ e∈(physicalCall (rootCall (os:=os) (L:=L) i (focus i))).focus,
    ¬(e.1∈({z.val,x.val}:Finset ℕ) ∧ e.2∈({z.val,x.val}:Finset ℕ))
  seeds : edge z.val q.1.val∈g.toFinset ∧ edge q.1.val q.2.val∈g.toFinset ∧ edge x.val q.2.val∈g.toFinset
  labels : ([z.val,x.val,q.1.val,q.2.val] : List ℕ).Nodup

def p3InternalCost (n ell : ℕ) (σ D : ℝ) :=
  (3:ℝ)^2*(36*p3AbortConstant ell*(n:ℝ)^σ*(2*t4CutP n+(D^ell)⁻¹)*(scale D)^27)

def p3ExternalCost (n ell : ℕ) (σ D : ℝ) :=
  (4+ell:ℝ)^(3*ell)*(n:ℝ)^σ*(2/((n:ℝ)*t4CutP n)+(D^ell)⁻¹)*(scale D)^7

def p3AbortCost (n ell J B h : ℕ) (m σ D : ℝ) :=
  2*B*h/m+3*((scale D)^7/(J+1:ℝ))+p3InternalCost n ell σ D+3*h*p3ExternalCost n ell σ D

set_option maxHeartbeats 1500000 in
theorem p3_private_actual_abort_seed_mass
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (K ell M fuel J B : ℕ) {σ D : ℝ}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n)
    (hp1 : t4CutP n≤1) (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (hSmall : D^ell*t4CutP n≤1) (hSmall' : D^ell≤(n:ℝ)*t4CutP n)
    (hK : 3*ell+2≤K) (hK' : 4+ell≤K) (hEll : 4≤ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : 3*J+1≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<n ∧ e.2<n)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (z x : Fin n) (A : Finset (Fin n×Fin n)) (hDen : (n:ℝ)^2*(t4CutP n)^3/2≤(A.card:ℝ))
    (focus : (Fin n×Fin n)→Fin 3→Finset (HostEdge g))
    (G : ∀ q∈A,P3SeedReplayGeometry (g:=g) (os:=os) (L:=L) z x q (focus q))
    (hCal : ∀ q∈A,∀ X : Layout (Fin 3) os L,
      (X.stem++X.left).length≤3*J+1 → (X.stem++X.right).length≤3*J+1 →
      ∀ get : Address (Fin 3) g os L→ℝ,
      pathConditions get fuel (rootCall X.r (focus q X.r)) 1 (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (focus q X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X (focus q) D fuel)
    (i : I) (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (H : Finset ℕ)
    (hDummy : ∀ o,Sum.inr (i,o)∉S)
    (hSeen : ∀ T : OfferType os,Sum.inl T∈S→faceVerts T.val⊆H)
    (hOld : ∀ w∈H,w<n)
    (hAway : ∀ q∈A,q.1.val∉H → q.2.val∉H →
      ∀ r,DegreeFocusAway (rootCall (os:=os) (L:=L) r (focus q r)) H)
    (hHist : (A.filter (fun q=>q.1.val∈H ∨ q.2.val∈H)).card≤2*B*H.card) :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    (∑ q∈A,(μ {get | p3PlanChecked i (p3PlanCalls (os:=os) (L:=L) (focus q)) fuel (3*J) (1:ℝ) S get=none}).toReal)/(A.card:ℝ) ≤
      p3AbortCost n ell J B H.card A.card σ D := by
  classical
  dsimp only
  let Ω := Address (Fin 3) g os L→ℝ
  let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
  let hi := fun (T : Offer) (h:T∈os)=>hw T (List.mem_toFinset.mpr h)
  let plan (q : Fin n×Fin n) := pathThreeRootPlan (os:=os) (L:=L) (focus q) 1
  let roots (q : Fin n×Fin n) := fun c=>∃ t,(c,t)∈plan q
  let labels (q : Fin n×Fin n) : Finset ℕ := {z.val,x.val,q.1.val,q.2.val}
  let seed (q : Fin n×Fin n) := if h : q∈A then (G q h).seed else ∅
  have hs (q : Fin n×Fin n) (hq : q∈A) : seed q=(G q hq).seed := dif_pos hq
  let IsOld (q : Fin n×Fin n) := q.1.val∈H ∨ q.2.val∈H
  let Init (q : Fin n×Fin n) : Set Ω := if IsOld q then Set.univ else ∅
  let U (q : Fin n×Fin n) : Set Ω := {get | p3PlanChecked i (p3PlanCalls (os:=os) (L:=L) (focus q))
    fuel (3*J) (1:ℝ) S get=none}
  let Box : Set Ω := {get | ∀ o,get o∈Icc (0:ℝ) 1}
  let Cap (q : Fin n×Fin n) : Set Ω := {get | get∈Box ∧
    3*J<(trialsTrace (plan q) fuel get).countP degreeEntryBit}
  let Extra (q : Fin n×Fin n) : Set Ω :=
    p3ActualAnchoredExtra hi (roots q) (plan q) fuel (seed q) (labels q)∩
      {get | (trialsTrace (plan q) fuel get).countP degreeEntryBit≤3*J}
  let T := (Finset.univ : Finset (Fin 3)) ×ˢ H
  let Old (q : Fin n×Fin n) (p : Fin 3×ℕ) : Set Ω :=
    p3ActualOldMarkEvent (rootCall p.1 (focus q p.1)) (labels q) fuel (3*J) p.2
  have hd : 0<(A.card:ℝ) := (show 0<(n:ℝ)^2*(t4CutP n)^3/2 by positivity).trans_le hDen
  have hBox : ∀ᵐ get ∂μ,get∈Box :=
    (degree_unit_private_clocks_ae (Address (Fin 3) g os L)).mono (fun get h o=>(h o).1)
  have hPlan (q : Fin n×Fin n) (r : Call (Fin 3) g os L×ℝ) (hr : r∈plan q) :
      r.1=rootCall r.1.root (focus q r.1.root) ∧ r.2=1 := by
    obtain ⟨i,rfl⟩:=(path_three_root_plan_membership _ _ _).mp hr
    exact ⟨rfl,rfl⟩
  have hPlanReg (q : Fin n×Fin n) (hq : q∈A) (r : Call (Fin 3) g os L×ℝ) (hr : r∈plan q) :
      Regular (physicalCall r.1) := (hPlan q r hr).1.symm ▸ (G q hq).regular r.1.root
  have hPlanOwn (q : Fin n×Fin n) (hq : q∈A) (r : Call (Fin 3) g os L×ℝ) (hr : r∈plan q) :
      ∀ e∈(physicalCall r.1).focus,e∈(G q hq).seed ∧ (G q hq).owner e=r.1 := by
    rw [hPlan q r hr |>.1]
    exact (G q hq).owned _
  have hPlanCap (q : Fin n×Fin n) (r : Call (Fin 3) g os L×ℝ) (hr : r∈plan q) :
      fuel+r.1.history.back.length≤L+1 := by
    rw [(hPlan q r hr).1]
    simpa [rootCall] using hF
  have hU (q : Fin n×Fin n) (hq : q∈A) : (μ (U q)).toReal≤
      (if IsOld q then (1:ℝ) else 0)+(μ (Cap q)).toReal+(μ (Extra q)).toReal+
        ∑ p∈T,(μ (Old q p)).toReal := by
    have heq : μ (U q)=μ (U q∩Box) := by
      apply measure_congr
      filter_upwards [hBox] with get hg
      exact propext ⟨fun h=>⟨h,hg⟩,fun h=>h.1⟩
    rw [heq]
    have hSub : U q∩Box⊆Init q∪Cap q∪Extra q∪(⋃ p : T,Old q p.val) := by
      intro get hget
      by_cases hI : IsOld q
      · exact Or.inl (Or.inl (Or.inl (by simp [Init,hI])))
      have ha : q.1.val∉H := fun h=>hI (Or.inl h)
      have hb : q.2.val∉H := fun h=>hI (Or.inr h)
      have hP : degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject (3*J))
          (degreeFillEntryValue (1:ℝ) get) S [] (p3InstrumentedPlan fuel (plan q))=none := by
        have hh := hget.1
        change p3PlanChecked i (p3PlanCalls (os:=os) (L:=L) (focus q)) fuel (3*J) (1:ℝ) S get=none at hh
        unfold p3PlanChecked at hh
        rw [p3_priority_plan_real,p3_calls_deadline] at hh
        exact hh
      rcases p3_private_abort_cover i hi (plan q) fuel (3*J) (hPlanReg q hq) (hPlanCap q)
        (path_three_root_plan_pairwise _ _) (fun r hr=>(hPlan q r hr).2) (G q hq).seed (labels q)
        (G q hq).canonical (G q hq).seedEnds (G q hq).present (G q hq).triangleFree (G q hq).induced
        (G q hq).owner (hPlanOwn q hq) (G q hq).covered S H
        (fun row hr=> (hPlan q row hr).1.symm ▸ hAway q hq ha hb row.1.root)
        hDummy hSeen (degreeFillEntryValue (1:ℝ) get) hget.2 hP with hCap|hBad|⟨row,hr,w,hw',hOld⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hget.2,hCap⟩))
      · by_cases hC : 3*J<(trialsTrace (plan q) fuel get).countP degreeEntryBit
        · exact Or.inl (Or.inl (Or.inr ⟨hget.2,hC⟩))
        · exact Or.inl (Or.inr ⟨by simpa only [hs q hq] using hBad,Nat.le_of_not_gt hC⟩)
      · obtain ⟨r,rfl⟩:=(path_three_root_plan_membership _ _ _).mp hr
        exact Or.inr (mem_iUnion.mpr ⟨⟨(r,w),mem_product.mpr ⟨mem_univ _,hw'⟩⟩,hOld⟩)
    have hM₀ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hSub)
    have hA := degree_measure_union_real μ (Init q∪Cap q∪Extra q) (⋃ p : T,Old q p.val)
    have hB := degree_measure_union_real μ (Init q∪Cap q) (Extra q)
    have hC := degree_measure_union_real μ (Init q) (Cap q)
    have hW := degree_measure_cover_real μ T (⋃ p : T,Old q p.val) (Old q) (fun _ h=>h)
    have h0 : (μ (Init q)).toReal = if IsOld q then 1 else 0 := by
      by_cases h : IsOld q <;> simp [Init,h]
    rw [h0] at hC
    linarith
  have hSingle (q : Fin n×Fin n) (hq : q∈A) (r : Fin 3) (p : List (OfferType os))
      (hp' : p.length≤L+1) (hLen : p.length≤3*J+1) (get : Ω)
      (hP : pathConditions get fuel (rootCall r (focus q r)) 1 p) :
      SiteCalibrated (singleLayout r p hp') (focus q) D fuel := by
    apply hCal q hq (singleLayout r p hp') (by simpa [singleLayout] using hLen)
      (by simp [singleLayout]) get hP
    cases fuel <;> trivial
  have hCap (q : Fin n×Fin n) (hq : q∈A) :
      (μ (Cap q)).toReal≤3*((scale D)^7/(J+1:ℝ)) := by
    exact p3_total_visit_cap hw (focus q) fuel J M hF (by omega) (G q hq).regular
      D (lt_of_lt_of_le zero_lt_one hD1) hM' hM
      (fun i p hp' hLen get hP=>hSingle q hq i p hp' (by omega) get hP)
  have hExtra' : (∑ q∈A,(μ (Extra q)).toReal)/(A.card:ℝ)≤p3InternalCost n ell σ D := by
    have h := p3_true_anchored_capped_first_extra_mass hw M hM focus fuel hF 1 A z x σ D ell (3*J)
      (fun q hq=> (G q hq).regular) hRange hM' hn hp hD1 hEll hDen
      (fun q hq X ha hb ⟨get,hl,hr⟩=>hCal q hq X (by omega) (by omega) get hl hr)
      K hp1 hD hSmall hK (by omega) hCut plan roots seed
      (fun q _=>hPlan q) (by intro q _; simp [plan,pathThreeRootPlan,List.ofFn_succ])
      (fun q _=>path_three_root_plan_pairwise _ _)
      (by intro q hq row hr e he; exact (G q hq).seedEnds _ ((hPlanOwn q hq row hr e he).1))
      (by intro q hq row hr; rw [(hPlan q row hr).1]; exact (G q hq).anchors _)
      (fun q hq=>(G q hq).seeds) (fun q hq=>(G q hq).labels)
    simpa only [Finset.card_univ,Fintype.card_fin,p3InternalCost] using h
  have hOldCost (p : Fin 3×ℕ) (hp' : p∈T) :
      (∑ q∈A,(μ (Old q p)).toReal)/(A.card:ℝ) ≤ p3ExternalCost n ell σ D := by
    let v : Fin n := ⟨p.2,hOld _ (mem_product.mp hp').2⟩
    exact p3_actual_one_old_mark_budget hw p.1 n K ell M fuel (3*J) hCut hn hp hp1 hD hD1
      hSmall' hK' (by omega) hM hM' hF (by omega) hg hRange z x v A hDen focus
      (fun q hq=>(G q hq).seeds) (fun q hq=>(G q hq).labels)
      (fun q hq=>(G q hq).regular p.1) (by intro q hq e he; exact (G q hq).seedEnds _ ((G q hq).owned p.1 e he).1)
      (fun q hq=>(G q hq).anchors p.1)
      (fun q hq p hp' hLen get hP=>hSingle q hq _ p hp' (by omega) get hP)
  have hInit : (∑ q∈A,if IsOld q then (1:ℝ) else 0)≤2*(B:ℝ)*H.card := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hHist
  have hCapA : (∑ q∈A,(μ (Cap q)).toReal)/(A.card:ℝ)≤3*((scale D)^7/(J+1:ℝ)) := by
    apply (div_le_iff₀ hd).mpr
    simpa [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum hCap
  have hOldA : (∑ q∈A,∑ p∈T,(μ (Old q p)).toReal)/(A.card:ℝ)≤
      3*(H.card:ℝ)*p3ExternalCost n ell σ D := by
    rw [sum_comm,Finset.sum_div]
    have hT := sum_le_sum hOldCost
    simpa [T,card_product,card_univ,Fintype.card_fin,nsmul_eq_mul] using hT
  apply (div_le_div_of_nonneg_right (sum_le_sum hU) hd.le).trans
  simp only [sum_add_distrib,add_div]
  exact add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right hInit hd.le) hCapA) hExtra') hOldA

end
end JSP960.TerminalDegreeAdaptive.ManySpines

#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_private_actual_abort_seed_mass
