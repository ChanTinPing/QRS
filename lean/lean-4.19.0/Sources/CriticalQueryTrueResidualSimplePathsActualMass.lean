module

public import CriticalQueryTrueResidualSimplePathsGlobalMass
public import CriticalQueryTrueResidualSimplePathsManyTape
public import TerminalDegreeActualInternalRoster
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open CanonicalDefect SeedOrigin Chronological
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} [Fintype Root] {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

def p3ActualAnchoredExtra
    (hi : ∀ T∈os,Eligible g T)
    (roots : Call Root g os L→Prop) (plan : List (Call Root g os L × ℝ)) (fuel : ℕ)
    (seed : Finset Edge) (U : Finset ℕ) : Set (Address Root g os L→ℝ) :=
  {get | (∀ o,get o∈Icc (0:ℝ) 1) ∧
    ∃ (pre post : List (Event (Op Root g os L))) (q : Op Root g os L),
      trialsTrace plan fuel get=pre.map CanonicalDefect.erase++Event.enter q.1::post.map CanonicalDefect.erase ∧
      ∃ G : ExtraAt (spec hi roots) pre.reverse q,
        Origin seed U G.before.state ∧
        ∀ j∈U,j∈G.before.state.known ∧ G.before.state.data.rank j=0}

/-- All actual first extras on a three-edge P3 seed, sampled with the
same uniform initial seed law used for terminal query probability. -/
theorem p3_true_anchored_first_extra_mass
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) 
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (S : Finset (Fin n×Fin n)) (z x : Fin n)
    (σ D : ℝ) (s₀ : ℕ)
    (hReg : ∀ q∈S,∀ r,Regular (physicalCall (p3LayerCall (L:=L) (os:=os) focus r q)))
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hM2 : (M:ℝ)≤2*D) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hD : 1≤D) (hS₀ : 4≤s₀)
    (hDen : (n:ℝ)^2*(t4CutP n)^3/2≤(S.card:ℝ))
    (hSite : ∀ q∈S,∀ X : Layout Root os L,
      (∃ get : Address Root g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus q X.r)) t (X.stem++X.left) ∧
        pathConditions get fuel (rootCall X.s (focus q X.s)) t (X.stem++X.right)) →
      SiteCalibrated X (focus q) D fuel)

    (K : ℕ) (hp1 : t4CutP n≤1) (hDscale : D=(n:ℝ)*(t4CutP n)^2)
    (hSmall : D^s₀*t4CutP n≤1) (hK1 : 3*s₀+2≤K) (hK2 : s₀+4≤K)
    (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (plan : (Fin n×Fin n)→List (Call Root g os L × ℝ))
    (roots : (Fin n×Fin n)→Call Root g os L→Prop)
    (seed : (Fin n×Fin n)→Finset Edge)
    (hPlan : ∀ q∈S,∀ w∈plan q,w.1=rootCall w.1.root (focus q w.1.root) ∧ w.2=t)
    (hPlanNonempty : ∀ q∈S,(plan q).head?.isSome)
    (hPlanRoot : ∀ q∈S,(plan q).Pairwise (fun a b=>a.1.root≠b.1.root))
    (hInside : ∀ q∈S,∀ w∈plan q,focusInside w.1 ({z.val,x.val,q.1.val,q.2.val}:Finset ℕ))
    (hAvoid : ∀ q∈S,∀ w∈plan q,∀ e∈(physicalCall w.1).focus,
      ¬(e.1∈({z.val,x.val}:Finset ℕ) ∧ e.2∈({z.val,x.val}:Finset ℕ)))
    (hSeeds : ∀ q∈S,edge z.val q.1.val∈g.toFinset ∧ edge q.1.val q.2.val∈g.toFinset ∧
      edge x.val q.2.val∈g.toFinset)
    (hLabels : ∀ q∈S,([z.val,x.val,q.1.val,q.2.val] : List ℕ).Nodup) :
    let hi := fun T h=>hw T (List.mem_toFinset.mpr h)
    let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
    let E := fun q=>p3ActualAnchoredExtra hi (roots q) (plan q) fuel (seed q)
      ({z.val,x.val,q.1.val,q.2.val}:Finset ℕ)
    (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤
      (Fintype.card Root:ℝ)^2*(36*p3AbortConstant s₀*(n:ℝ)^σ*(2*t4CutP n+(D^s₀)⁻¹)*(scale D)^27) := by
  classical
  dsimp only
  apply p3_actual_layout_cover_mass hw M hM focus fuel hFuel t S z x σ D s₀
    hReg hRange hM2 hn hp hD hS₀ hDen hSite
  intro q hq get hE
  obtain ⟨hCube,pre,post,e,hSplit,G,hOrigin,hInit⟩:=hE
  let hi := fun (T : Offer) (h : T∈os)=>hw T (List.mem_toFinset.mpr h)
  have hNo := trials_trace_nodup (plan q) fuel get (by
    intro v hv
    rw [(hPlan q hq v hv).1]
    simpa [rootCall] using! hFuel) (hPlanRoot q hq)
  have hR (v : Call Root g os L×ℝ) (hv : v∈plan q) :
      Regular (physicalCall v.1) := (hPlan q hq v hv).1.symm ▸ hReg q hq v.1.root
  have hNe : ∃ row,row∈plan q := by
    have h := hPlanNonempty q hq
    cases hcase : plan q with
    | nil => simp [hcase] at h
    | cons a as => exact ⟨a,List.mem_cons_self⟩
  obtain ⟨row,hRow⟩:=hNe
  obtain ⟨X,hL,hR',hChart⟩:=p3_actual_first_extra_layout_words hi (focus q) t (hPlan q hq) hFuel
    s₀ hK1 hK2 hSmall hNo row hRow (roots q) pre post e hSplit G z x q.1 q.2 (seed q) hOrigin hInit
    hR (hInside q hq) (hAvoid q hq) (hSeeds q hq) (hLabels q hq)
    hRange hCut hn hp hp1 hDscale hD
  have hB₁ := degree_path_condition_length _ _ _ _ _ hL
  have hB₂ := degree_path_condition_length _ _ _ _ _ hR'
  simp only [List.length_append] at hB₁ hB₂
  let j : P3MassLayer Root fuel := ((X.r,X.s),⟨X.stem.length,by omega⟩,⟨X.left.length,by omega⟩,
    ⟨X.right.length,by omega⟩)
  refine ⟨j,?_⟩
  have hC : p3LayerChart (L:=L) (os:=os) focus X.r X.s z x σ D s₀ X.stem.length X.left.length X.right.length
      (q,p3LayoutWords X) := hChart
  have hIn := p3_actual_layout_mem_closed_layer focus fuel t S q hq z x σ D s₀ X get hL hR' hC
  exact mem_iUnion.mpr ⟨⟨(q,p3LayoutWords X),mem_filter.mpr ⟨hIn,rfl⟩⟩,hCube,hL,hR'⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_true_anchored_first_extra_mass
