module

public import CriticalQueryTrueResidualSimplePathsNativeGridLaw
public import CriticalQueryTrueResidualSimplePathsThreeQueries
public import TerminalDegreeNativeGridLaw
public import TerminalDegreeExactPhysicalAnswer
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _

def p3RankTruth (x z : Fin N) (e : GridRank (OfferType os)) (a : Fin N×Fin N) : Bool :=
  pathSeedSurvives (degreePhysicalGraph N (scan g (List.ofFn (fun i=>(e i).1))).1) x z a

theorem p3_grid_truth_eq_rank {m : ℕ} (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (hf : Fintype.card (OfferType os)≤fuel)
    (x z : Fin N) (a : Fin N×Fin N)
    (hDistinct : z≠a.1 ∧ a.1≠a.2 ∧ a.2≠x)
    (focus : Fin 3→Finset (HostEdge g))
    (hFocus : ∀ i,physicalFocus (focus i)={pathSeedRoot z.val a.1.val a.2.val x.val i})
    (clock : OfferType os→Fin (m+1)) (e : GridRank (OfferType os))
    (h : gridChamber e clock) :
    p3CanonicalTruth (p3PlanCalls (os:=os) (L:=L) focus) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (clock o.2)) = p3RankTruth (g:=g) x z e a := by
  have ht : StrictMono ((fun o=>Fin.castSucc (clock o))∘e) := by
    intro i j hij
    simpa [Function.comp_def] using h hij
  have hcut : ∀ o,Fin.castSucc (clock o)<Fin.last (m+1) := by simp
  have hh := actual_P3_three_queries_one_terminal (L:=L) hi hg e
    (fun o=>Fin.castSucc (clock o)) ht (Fin.last (m+1)) hcut fuel hf
    z.val a.1.val a.2.val x.val focus hFocus
  apply Bool.eq_iff_iff.mpr
  rw [p3RankTruth]
  simp only [p3CanonicalTruth,p3PlanCalls,List.all_eq_true,List.mem_ofFn,
    pathSeedSurvives,decide_eq_true_eq]
  have hRoot : (∀ y : Call (Fin 3) g os L, (∃ i,rootCall (os:=os) (L:=L) i (focus i)=y)→
      (canonicalVisits y fuel (Fin.last (m+1)) (fun o=>Fin.castSucc (clock o.2))).2=true) ↔
    ∀ i : Fin 3,
      (canonicalVisits (rootCall (os:=os) (L:=L) i (focus i)) fuel (Fin.last (m+1))
        (fun o=>Fin.castSucc (clock o.2))).2=true := by
    constructor
    · exact fun k i=>k _ ⟨i,rfl⟩
    · rintro k y ⟨i,rfl⟩
      exact k i
  rw [hRoot,hh]
  simp only [degreePhysicalGraph,List.mem_toFinset]
  constructor
  · intro ht
    exact ⟨⟨hDistinct.1,ht 0⟩,⟨hDistinct.2.1,ht 1⟩,⟨hDistinct.2.2,ht 2⟩⟩
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    · exact h₀.2
    · exact h₁.2
    · exact h₂.2

theorem p3_native_rank_probability {R fuel J M : ℕ} {q δ : ℝ}
    (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (hf : Fintype.card (OfferType os)≤fuel)
    (x z : Fin N) (S : Finset (Fin N×Fin N)) (hS : S.Nonempty)
    (focus : (Fin N×Fin N)→Fin 3→Finset (HostEdge g))
    (hDistinct : ∀ a∈S,z≠a.1 ∧ a.1≠a.2 ∧ a.2≠x)
    (hFocus : ∀ a∈S, ∀ i,physicalFocus (focus a i)={pathSeedRoot z.val a.1.val a.2.val x.val i})
    (hc : ∀ a ∈ S, (∀ r∈p3PlanCalls (os:=os) (L:=L) (focus a),Regular (physicalCall r)) ∧
      (∀ r∈p3PlanCalls (os:=os) (L:=L) (focus a),fuel+r.history.back.length≤L+1) ∧
      (p3PlanCalls (os:=os) (L:=L) (focus a)).Pairwise (fun r s=>r.root≠s.root) ∧
      (p3PlanCalls (os:=os) (L:=L) (focus a)).length≤3)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset
      (fun a ha=>hi a (List.mem_toFinset.mp ha))).offers e).card≤M)
    (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (m₀ : ℕ)
    (hRate : ∀ m≥m₀, ∀ h : List ((Fin N×Fin N)×P3DriverRecord g os L R m),
      let k := join (uniformRootLaw S hS) (p3DriverPrivate (·∈S) (fun a=>p3PlanCalls (focus a)) fuel J M h)
      (1-δ)*q^3≤probability k (fun z=>degreeLowerCertificate z.2.2=true) ∧
      probability k (fun z=>degreeUpperCertificate z.2.2=true)≤(1+δ)*q^3) :
    let f := terminalSeedDegreeFraction (uniformRootLaw S hS) (p3RankTruth (g:=g) (os:=os) x z)
    probability (uniformFinite (GridRank (OfferType os)))
      (fun e=>f e≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f e)≤
      4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := by
  classical
  dsimp only
  let p := uniformRootLaw S hS
  let f := terminalSeedDegreeFraction p (p3RankTruth (g:=g) (os:=os) x z)
  apply degree_uniform_mesh_error_elimination _ ((Fintype.card (OfferType os):ℝ)^2) _ m₀
  intro m hm
  let c := fun a=>p3PlanCalls (os:=os) (L:=L) (focus a)
  let t := p3GridTruth (m:=m) (·∈S) c fuel
  let j := terminalSeedDegreeFraction p t
  have hG := p3_native_grid_probability (fun a ha=>hi a (List.mem_toFinset.mp ha))
    (·∈S) c p hc hM hq hδ hδ3 (hRate m hm)
  have he (u) (e) (hu : gridChamber e u) : j u=f e := by
    apply le_antisymm
    · apply degree_probability_mono_on_support
      intro a ha h
      have hs : a∈S := by
        by_contra hh
        simp [p,uniformRootLaw,hh] at ha
      have eq := p3_grid_truth_eq_rank (L:=L) hi hg hf x z a (hDistinct a hs)
        (focus a) (hFocus a hs) u e hu
      simpa [t,p3GridTruth,hs,c,eq] using h
    · apply degree_probability_mono_on_support
      intro a ha h
      have hs : a∈S := by
        by_contra hh
        simp [p,uniformRootLaw,hh] at ha
      have eq := p3_grid_truth_eq_rank (L:=L) hi hg hf x z a (hDistinct a hs)
        (focus a) (hFocus a hs) u e hu
      simpa [t,p3GridTruth,hs,c,eq] using h
  have hRank := grid_event_to_uniform_rank m
    (fun u=>j u≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤j u)
    (fun e=>f e≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f e)
    (fun u e hu=>by dsimp only; rw [he u e hu])
  have hh := (abs_le.mp hRank).1
  change probability _ (fun u=>j u≤_ ∨ _≤j u)≤_ at hG
  change probability _ (fun e=>f e≤_ ∨ _≤f e)≤_
  linarith

#print axioms p3_native_rank_probability
#print axioms p3_grid_truth_eq_rank
end
end JSP960.TerminalDegreeAdaptive.ManySpines

