module

public import CriticalQueryTrueResidualSimplePathsManyBirthOwnership
public import CriticalQueryTrueResidualSimplePathsDisjointFresh
public import CriticalQueryTrueResidualSimplePathsForkAnchorTriples
public import TerminalDegreeFirstExtraForkChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout ActualSpines
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {fuel : ℕ} {get : Address Root g os L→ℝ}

/-- The first extra's true chronological witness can be encoded
with parents on one of the same-root fork or distinct-root arms.
The consequence retains exact label and face-set support. -/
theorem p3_selected_spines_actual_chart
    (hi : ∀ T∈os,Eligible g T) (focus : Root→Finset (HostEdge g))
    (plan : List (Call Root g os L × ℝ)) (t : ℝ)
    (hPlan : ∀ p∈plan,p.1=rootCall p.1.root (focus p.1.root) ∧ p.2=t)
    (hFuel : fuel≤L+1)
    (hN : (trialsTrace plan fuel get).Nodup)
    (U anchors : Finset ℕ) (hAnch : anchors⊆U)
    (hReg : ∀ row∈plan,Regular (physicalCall row.1))
    (hInside : ∀ row∈plan, focusInside row.1 U)
    (hAvoid : ∀ row∈plan,∀ e∈(physicalCall row.1).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (P Q : TrialSpine plan fuel get) (born : Address Root g os L→ℕ)
    (hI : Set.InjOn born (↑(addresses P Q).toFinset : Set (Address Root g os L)))
    (hFree : ∀ o∈addresses P Q,born o∉U)
    (hBorn : ∀ o∈addresses P Q,BornOver o (born o)) :
    ∃ ts : List (ℕ×ℕ×ℕ), degreeDagTriples U ts ∧ ts.length≤P.path.length+Q.path.length ∧
      (∀ w∈ts,edge w.1 w.2.1∈g.toFinset ∧ edge w.1 w.2.2∈g.toFinset ∧
        ¬(w.2.1∈anchors ∧ w.2.2∈anchors)) ∧
      (∀ y, y∈ts.map Prod.fst ↔ ∃ o∈addresses P Q,born o=y) ∧
      (∀ w∈ts,∃ o∈addresses P Q,faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ)) := by
  classical
  have hFin (a : Call Root g os L) (p : List (OfferType os)) :
      (ancestryAddresses a p).map (fun o=>faceVerts o.2.1)=p.map (faceVerts ∘ Subtype.val) := by
    rw [show (ancestryAddresses a p).map (fun o=>faceVerts o.2.1)=
        ((ancestryAddresses a p).map Prod.snd).map (faceVerts ∘ Subtype.val) by rw [List.map_map];rfl,
        ancestry_map_offer]
  by_cases hh : P.start.root=Q.start.root
  · obtain ⟨p,hp⟩:=hPlan (P.start,P.limit) P.origin
    obtain ⟨q,hq⟩:=hPlan (Q.start,Q.limit) Q.origin
    dsimp only at p q hp hq
    let c := rootCall (L:=L) (os:=os) P.start.root (focus P.start.root)
    have hp' : P.start=c := p
    have hq' : Q.start=c := by rw [q,←hh]
    have hPr : pathConditions get fuel c t P.path := by simpa only [hp',hp] using P.conditions
    have hQr : pathConditions get fuel c t Q.path := by simpa only [hq',hq] using Q.conditions
    obtain ⟨stem,l,r,hl,hr,hCommon⟩ := pair_paths_share_exact_stem P.path Q.path
    have hAddr : addresses P Q=DegreeSpineCodes c (stem++l) (stem++r) := by
      unfold addresses TrialSpine.addresses DegreeSpineCodes
      rw [←hl,←hr,hp',hq']
    have hFresh := degree_fork_births_fresh P.start.root (focus P.start.root) stem l r
      (hl ▸ P.lengthBound.trans hFuel) (hr ▸ Q.lengthBound.trans hFuel)
      (fun p hp hq=>(hCommon p).mp ⟨hl.symm ▸ hp,hr.symm ▸ hq⟩) born U (hAddr ▸ hI) (hAddr ▸ hFree)
    have hB : ∀ o∈DegreeSpineCodes c (stem++l) (stem++r),BornOver o (born o) := hAddr ▸ hBorn
    have hKS (o) (ho : o∈ancestryAddresses c stem) : born o∉anchors := by
      have hO : o∈DegreeSpineCodes c (stem++l) (stem++r) := by
        apply List.mem_append_left _
        rw [degree_ancestry_append]
        exact List.mem_append_left _ ho
      exact fun h=>hFree o (hAddr.symm ▸ hO) (hAnch h)
    obtain ⟨H,A,B,hH,hA,hB',hHW,hAW,hBW,hDag,hPos⟩:=
      p3_actual_fork_triples_one_anchor hi c get fuel t stem l r (hl ▸ hPr) (hr ▸ hQr)
        (hp' ▸ hReg _ P.origin) U (hp' ▸ hInside _ P.origin) anchors hAnch
        (hp' ▸ hAvoid _ P.origin) born hB hKS hFresh
    refine ⟨H++A++B,hDag,?_,hPos,?_,?_⟩
    · have h1 := congrArg List.length hHW
      have h2 := congrArg List.length hAW
      have h3 := congrArg List.length hBW
      simp only [List.length_map] at h1 h2 h3
      rw [hl,hr]
      simp only [List.length_append]
      omega
    · intro y
      rw [List.map_append,List.map_append,hH,hA,hB',hAddr]
      unfold DegreeSpineCodes
      rw [degree_ancestry_append,degree_ancestry_append]
      simp only [List.mem_append,List.mem_map]
      constructor
      · rintro ((⟨o,ho,he⟩|⟨o,ho,he⟩)|⟨o,ho,he⟩)
        · exact ⟨o,Or.inl (Or.inl ho),he⟩
        · exact ⟨o,Or.inl (Or.inr ho),he⟩
        · exact ⟨o,Or.inr (Or.inr ho),he⟩
      · rintro ⟨o,((ho|ho)|(ho|ho)),he⟩
        · exact Or.inl (Or.inl ⟨o,ho,he⟩)
        · exact Or.inl (Or.inr ⟨o,ho,he⟩)
        · exact Or.inl (Or.inl ⟨o,ho,he⟩)
        · exact Or.inr ⟨o,ho,he⟩
    · intro w hw
      have hMember : ({w.1,w.2.1,w.2.2}:Finset ℕ)∈
        (ancestryAddresses c stem++ancestryAddresses (follow c stem) l++
          ancestryAddresses (follow c stem) r).map (fun o=>faceVerts o.2.1) := by
        rw [List.map_append,List.map_append,hFin,hFin,hFin,hHW,hAW,hBW,
          ←List.map_append,←List.map_append]
        exact List.mem_map.mpr ⟨w,hw,rfl⟩
      obtain ⟨o,ho,he⟩ := List.mem_map.mp hMember
      refine ⟨o,?_,he⟩
      rw [hAddr]
      unfold DegreeSpineCodes
      rw [degree_ancestry_append,degree_ancestry_append]
      simp only [List.mem_append] at ho ⊢
      tauto
  · have hFresh := distinct_root_spine_fresh P Q hN hh born U hI hFree
    obtain ⟨A,B,hA,hB,hAW,hBW,hDag,hPos⟩:=
      p3_disjoint_triples_one_anchor hi P.start Q.start get fuel P.limit Q.limit P.path Q.path
        P.conditions Q.conditions (hReg _ P.origin) (hReg _ Q.origin) U
        (hInside _ P.origin) (hInside _ Q.origin) anchors hAnch
        (hAvoid _ P.origin) (hAvoid _ Q.origin) born hBorn hFresh
    refine ⟨A++B,hDag,?_,hPos,?_,?_⟩
    · have h1 := congrArg List.length hAW
      have h2 := congrArg List.length hBW
      simp only [List.length_map] at h1 h2
      simp only [List.length_append]
      omega
    · intro y
      rw [List.map_append,hA,hB,←List.map_append]
      exact List.mem_map
    · intro w hw
      have hW : ({w.1,w.2.1,w.2.2}:Finset ℕ)∈(addresses P Q).map (fun o=>faceVerts o.2.1) := by
        rw [addresses,List.map_append,hFin,hFin,hAW,hBW,←List.map_append]
        exact List.mem_map.mpr ⟨w,hw,rfl⟩
      exact List.mem_map.mp hW

end
end JSP960.TerminalDegreeAdaptive.ManySpines

