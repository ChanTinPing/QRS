module

public import CriticalQueryTrueResidualSimplePathsAlignedArm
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

theorem p3_selected_spines_layout_chart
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
      (∀ w∈ts,∃ o∈addresses P Q,faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ)) ∧
      (∀ o∈addresses P Q,∃ w∈ts,born o=w.1 ∧ faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ)) ∧
      (∃ X : Layout Root os L, X.r=P.start.root ∧ X.s=Q.start.root ∧
        X.stem++X.left=P.path ∧ X.stem++X.right=Q.path ∧
        (X.stem++X.left++X.right).map (faceVerts ∘ Subtype.val)=ts.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
        ts.length=X.stem.length+X.left.length+X.right.length ∧
        ∀ d z y,
          let i := min d X.stem.length+(d-P.path.length)
          let C := degreeFocusVertices (follow P.start (P.path.take d))
          let D := degreeFocusVertices (follow Q.start (Q.path.take i))
          p3SmallBoundary (ts.drop d) z y⊆C∪D∪{z,y} ∧
          (p3SmallBoundary (ts.drop d) z y).card≤10) := by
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
    refine ⟨H++A++B,hDag,?_,hPos,?_,?_,?_,?_⟩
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
    · have hAddr' :
          ∀ o∈addresses P Q,o∈ancestryAddresses c stem++ancestryAddresses (follow c stem) l++
            ancestryAddresses (follow c stem) r := by
        intro o ho
        rw [hAddr] at ho
        unfold DegreeSpineCodes at ho
        rw [degree_ancestry_append,degree_ancestry_append] at ho
        simp only [List.mem_append] at ho ⊢
        tauto
      intro o ho
      have hs1 := list_map_pair_of_maps (f:=born) (g:=fun o=>faceVerts o.2.1)
        (f':=Prod.fst) (g':=fun w : ℕ×ℕ×ℕ=>({w.1,w.2.1,w.2.2}:Finset ℕ))
        hH.symm ((hFin c stem).trans hHW)
      have hs2 := list_map_pair_of_maps (f:=born) (g:=fun o=>faceVerts o.2.1)
        (f':=Prod.fst) (g':=fun w : ℕ×ℕ×ℕ=>({w.1,w.2.1,w.2.2}:Finset ℕ))
        hA.symm ((hFin (follow c stem) l).trans hAW)
      have hs3 := list_map_pair_of_maps (f:=born) (g:=fun o=>faceVerts o.2.1)
        (f':=Prod.fst) (g':=fun w : ℕ×ℕ×ℕ=>({w.1,w.2.1,w.2.2}:Finset ℕ))
        hB'.symm ((hFin (follow c stem) r).trans hBW)
      have hW : (born o,faceVerts o.2.1)∈(H++A++B).map
          (fun w=>(w.1,({w.1,w.2.1,w.2.2}:Finset ℕ))) := by
        rw [List.map_append,List.map_append,←hs1,←hs2,←hs3,←List.map_append,←List.map_append]
        exact List.mem_map.mpr ⟨o,hAddr' o ho,rfl⟩
      obtain ⟨w,hw,he⟩:=List.mem_map.mp hW
      exact ⟨w,hw,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    · let X : Layout Root os L :=
          ⟨P.start.root,Q.start.root,stem,l,r,fun h=>(h hh).elim,
            fun _ p hp hq=>(hCommon p).mp ⟨hl.symm ▸ hp,hr.symm ▸ hq⟩,
            hl ▸ P.lengthBound.trans hFuel,hr ▸ Q.lengthBound.trans hFuel⟩
      have hW : (X.stem++X.left++X.right).map (faceVerts ∘ Subtype.val)=
          (H++A++B).map (fun w=>{w.1,w.2.1,w.2.2}) := by
        dsimp only [X]
        simp only [List.map_append,hHW,hAW,hBW]
      have hWL : (H++A++B).length=X.stem.length+X.left.length+X.right.length := by
        have h0:=congrArg List.length hW
        simpa [Nat.add_assoc] using h0.symm
      refine ⟨X,rfl,rfl,hl.symm,hr.symm,hW,hWL,?_⟩
      · intro d z y
        have hHA : (H++A).map Prod.fst=(ancestryAddresses c (stem++l)).map born := by
          rw [degree_ancestry_append,List.map_append,List.map_append,hH,hA]
        have hHB : (H++B).map Prod.fst=(ancestryAddresses c (stem++r)).map born := by
          rw [degree_ancestry_append,List.map_append,List.map_append,hH,hB']
        have hFA : (stem++l).map (faceVerts ∘ Subtype.val)=(H++A).map
            (fun w=>{w.1,w.2.1,w.2.2}) := by simp only [List.map_append,hHW,hAW]
        have hFB : (stem++r).map (faceVerts ∘ Subtype.val)=(H++B).map
            (fun w=>{w.1,w.2.1,w.2.2}) := by simp only [List.map_append,hHW,hBW]
        let j := min d H.length+(d-H.length-A.length)
        have hSubA : H++A <+ H++A++B := List.sublist_append_left _ _
        have hSubB : H++B <+ H++A++B := by
          rw [List.append_assoc]
          exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
        have hba (o) (ho : o∈ancestryAddresses c (stem++l)) : BornOver o (born o) :=
          hB o (List.mem_append_left _ ho)
        have hbb (o) (ho : o∈ancestryAddresses c (stem++r)) : BornOver o (born o) :=
          hB o (List.mem_append_right _ ho)
        obtain ⟨hC,hLC⟩:=p3_aligned_arm_late_cover hi c (stem++l) t (hl ▸ hPr)
          (hp' ▸ hReg _ P.origin) U (hp' ▸ hInside _ P.origin) born hba _ hHA hFA _ hDag hSubA d
        obtain ⟨hD,hRD⟩:=p3_aligned_arm_late_cover hi c (stem++r) t (hr ▸ hQr)
          (hq' ▸ hReg _ Q.origin) U (hq' ▸ hInside _ Q.origin) born hbb _ hHB hFB _ hDag hSubB j
        have hHL : H.length=stem.length := by simpa using (congrArg List.length hHW).symm
        have hAL : A.length=l.length := by simpa using (congrArg List.length hAW).symm
        have hj : j=min d H.length+(d-P.path.length) := by
          unfold j
          rw [hl,hHL,hAL,List.length_append,Nat.sub_sub]
        dsimp only [X] at hC hD hLC hRD ⊢
        rw [hp',hq',hl,hr]
        rw [←hl]
        have he : min d stem.length+(d-P.path.length)=j := by rw [hj,hHL]
        rw [he,hl]
        exact p3_late_boundary_cover_two H A B d z y _ _ hC hD hLC hRD
  · have hFresh := distinct_root_spine_fresh P Q hN hh born U hI hFree
    obtain ⟨A,B,hA,hB,hAW,hBW,hDag,hPos⟩:=
      p3_disjoint_triples_one_anchor hi P.start Q.start get fuel P.limit Q.limit P.path Q.path
        P.conditions Q.conditions (hReg _ P.origin) (hReg _ Q.origin) U
        (hInside _ P.origin) (hInside _ Q.origin) anchors hAnch
        (hAvoid _ P.origin) (hAvoid _ Q.origin) born hBorn hFresh
    refine ⟨A++B,hDag,?_,hPos,?_,?_,?_,?_⟩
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

    · intro o ho
      have hs1 := list_map_pair_of_maps (f:=born) (g:=fun o=>faceVerts o.2.1)
        (f':=Prod.fst) (g':=fun w : ℕ×ℕ×ℕ=>({w.1,w.2.1,w.2.2}:Finset ℕ))
        hA.symm ((hFin P.start P.path).trans hAW)
      have hs2 := list_map_pair_of_maps (f:=born) (g:=fun o=>faceVerts o.2.1)
        (f':=Prod.fst) (g':=fun w : ℕ×ℕ×ℕ=>({w.1,w.2.1,w.2.2}:Finset ℕ))
        hB.symm ((hFin Q.start Q.path).trans hBW)
      have hW : (born o,faceVerts o.2.1)∈(A++B).map
          (fun w=>(w.1,({w.1,w.2.1,w.2.2}:Finset ℕ))) := by
        rw [List.map_append,←hs1,←hs2,←List.map_append]
        exact List.mem_map.mpr ⟨o,ho,rfl⟩
      obtain ⟨w,hw,he⟩:=List.mem_map.mp hW
      exact ⟨w,hw,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    · let X : Layout Root os L :=
          ⟨P.start.root,Q.start.root,[],P.path,Q.path,fun _=>rfl,
            fun h=> (hh h).elim,by simpa using P.lengthBound.trans hFuel,by simpa using Q.lengthBound.trans hFuel⟩
      have hW : (X.stem++X.left++X.right).map (faceVerts ∘ Subtype.val)=
          (A++B).map (fun w=>{w.1,w.2.1,w.2.2}) := by
        dsimp only [X]
        simp only [List.nil_append,List.map_append,hAW,hBW]
      have hWL : (A++B).length=X.stem.length+X.left.length+X.right.length := by
        have h0:=congrArg List.length hW
        simpa [X] using h0.symm
      refine ⟨X,rfl,rfl,rfl,rfl,hW,hWL,?_⟩
      intro d z y
      dsimp only [X]
      have hA' (o) (ho : o∈ancestryAddresses P.start P.path) : BornOver o (born o) :=
        hBorn o (List.mem_append_left _ ho)
      have hB' (o) (ho : o∈ancestryAddresses Q.start Q.path) : BornOver o (born o) :=
        hBorn o (List.mem_append_right _ ho)
      have hSubA : A <+ A++B := List.sublist_append_left _ _
      have hSubB : B <+ A++B := List.sublist_append_right _ _
      obtain ⟨hC,hLC⟩:=p3_aligned_arm_late_cover hi P.start P.path P.limit P.conditions
        (hReg _ P.origin) U (hInside _ P.origin) born hA' A hA hAW _ hDag hSubA d
      obtain ⟨hD,hRD⟩:=p3_aligned_arm_late_cover hi Q.start Q.path Q.limit Q.conditions
        (hReg _ Q.origin) U (hInside _ Q.origin) born hB' B hB hBW _ hDag hSubB (d-A.length)
      have hJ : A.length=P.path.length := by simpa using (congrArg List.length hAW).symm
      simp only [Nat.min_zero,Nat.zero_add,←hJ]
      have h := p3_late_boundary_cover_two [] A B d z y
        (degreeFocusVertices (follow P.start (P.path.take d)))
        (degreeFocusVertices (follow Q.start (Q.path.take (d-A.length)))) hC hD (by
          simpa only [List.nil_append] using hLC) (by
          simpa only [List.nil_append,List.length_nil,Nat.min_zero,Nat.zero_add,Nat.sub_zero] using hRD)
      simpa only [List.nil_append,List.length_nil,Nat.min_zero,Nat.zero_add,Nat.sub_zero] using h

end
end JSP960.TerminalDegreeAdaptive.ManySpines


#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_selected_spines_layout_chart
