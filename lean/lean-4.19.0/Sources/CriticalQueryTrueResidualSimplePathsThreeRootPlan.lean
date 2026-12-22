module

public import CriticalQueryTrueResidualSimplePathsManyTape
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological RegisteredSupport SeedOrigin CanonicalDefect
open SeedAndAncestors ScaffoldClosure PriorCompetition VisitUnique DefectPaths TapeSupport
open scoped List Classical
noncomputable section
variable {g : Graph} {os : List Offer} {L : ℕ}

def pathThreeRootPlan (focus : Fin 3→Finset (HostEdge g)) (t : ℝ) :
    List (Call (Fin 3) g os L × ℝ) :=
  List.ofFn (fun i : Fin 3=>(rootCall i (focus i),t))

theorem path_three_root_plan_membership (focus : Fin 3→Finset (HostEdge g)) (t : ℝ)
    (row : Call (Fin 3) g os L × ℝ) :
    row∈pathThreeRootPlan focus t ↔ ∃ i : Fin 3,row=(rootCall i (focus i),t) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem path_three_root_plan_focus_owner (focus : Fin 3→Finset (HostEdge g)) (t : ℝ)
    (N : Fin 3→Edge) (hInj : Function.Injective N)
    (hFocus : ∀ i,physicalFocus (focus i)={N i}) (seed : Finset Edge)
    (hSeed : ∀ i,N i∈seed) :
    ∃ owner : Edge→Call (Fin 3) g os L,
      ∀ q∈pathThreeRootPlan focus t,∀ e∈(physicalCall q.1).focus,e∈seed ∧ owner e=q.1 := by
  let root := fun i : Fin 3=>rootCall (os:=os) (L:=L) i (focus i)
  let owner := fun e : Edge=>if h : ∃ i,N i=e then root (Classical.choose h) else root 0
  refine ⟨owner,?_⟩
  intro q hq e he
  obtain ⟨i,rfl⟩ := (path_three_root_plan_membership focus t q).mp hq
  change e∈physicalFocus (focus i) at he
  rw [hFocus i,mem_singleton] at he
  subst e
  refine ⟨hSeed i,?_⟩
  unfold owner
  let h : ∃ j,N j=N i := ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact congrArg root (hInj (Classical.choose_spec h))

theorem path_three_root_plan_pairwise (focus : Fin 3→Finset (HostEdge g)) (t : ℝ) :
    (pathThreeRootPlan (L:=L) (os:=os) focus t).Pairwise (fun a b=>a.1.root≠b.1.root) := by
  unfold pathThreeRootPlan
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  simp [rootCall]

open ManySpines BirthLedger OwnerLedger

/-- Physical three-root plan: every repeated triangle type on the
complete true raw tape forces a selected two-spine scaffold. -/
theorem path_three_root_repeated_certificate (g : Graph) (os : List Offer) (L fuel : ℕ)
    (t : ℝ) (get : Address (Fin 3) g os L→ℝ)
    (hi : ∀ T∈os,Eligible g T) (hFuel : fuel≤L+1)
    (K : Finset ℕ) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hTF : TriangleFreeSeed (pathSeedClean g.toFinset K hCanon))
    (N : Fin 3→Edge) (hInj : Function.Injective N)
    (hSeed : ∀ i,N i∈pathSeedPhysicalInduced g.toFinset K) :
    let focus := fun i=>({⟨N i,(mem_filter.mp (hSeed i)).1⟩} : Finset (HostEdge g))
    let plan := pathThreeRootPlan (os:=os) (L:=L) focus t
    let seed := pathSeedPhysicalInduced g.toFinset K
    (¬NoConflict (fun o : Address (Fin 3) g os L=>o.2.1) (words (trialsTrace plan fuel get))) →
    ∃ P Q : TrialSpine plan fuel get,
      let j := (P.addresses++Q.addresses).toFinset.card
      ∃ V : Finset Nat,∃ E : Finset Edge,
        V.card≤K.card+j ∧ seed⊆E ∧ E⊆g.toFinset ∧ E.card=seed.card+2*j+1 ∧
        ∀ e∈E,e.1∈V ∧ e.2∈V := by
  dsimp only
  intro hRep
  let focus := fun i=>({⟨N i,(mem_filter.mp (hSeed i)).1⟩} : Finset (HostEdge g))
  let plan := pathThreeRootPlan (os:=os) (L:=L) focus t
  let seed := pathSeedPhysicalInduced g.toFinset K
  have hF (i : Fin 3) : physicalFocus (focus i)={N i} := by simp [focus,physicalFocus]
  obtain ⟨owner,hOwn⟩:=path_three_root_plan_focus_owner (os:=os) (L:=L) focus t N hInj hF seed hSeed
  have hReg : ∀ q∈plan,Regular (physicalCall q.1) := by
    intro q hq
    obtain ⟨i,rfl⟩:=(path_three_root_plan_membership focus t q).mp hq
    left
    change none=none ∧ (physicalFocus (focus i)).card=1
    simp [hF]
  have hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1 := by
    intro q hq
    obtain ⟨i,rfl⟩:=(path_three_root_plan_membership focus t q).mp hq
    simpa [rootCall,History.empty] using hFuel
  have hOld : ∀ x∈K,∀ y∈K,x≠y → edge x y∈g.toFinset → edge x y∈seed :=
    fun x hx y hy hxy he=>(path_seed_clean_agreement g.toFinset K hCanon x hx y hy hxy).mp he
  have hInside : ∀ q∈plan,focusInside q.1 K := fun q hq e he=>
    (mem_filter.mp ((hOwn q hq e he).1)).2
  have hh := trial_repeated_read_actual_scaffold plan fuel get hi hReg hCap
    (path_three_root_plan_pairwise focus t)
    (rootCall 0 (focus 0),t) (by apply (path_three_root_plan_membership _ _ _).mpr; exact ⟨0,rfl⟩)
    seed K (fun e he=>hCanon e (mem_filter.mp he).1) (fun e he=>(mem_filter.mp he).2)
    (fun e he=>(mem_filter.mp he).1) hTF hOld owner hOwn hInside hRep
  obtain ⟨P,Q,V,E,hV,hE,hHost,hCount,hEnds⟩ := hh
  refine ⟨P,Q,V,E,?_,hE,hHost,?_,hEnds⟩
  · convert hV
  · convert hCount

end
end JSP960.TerminalDegreeAdaptive

