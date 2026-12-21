module

public import CriticalQueryTrueResidualSimplePathsManyRoster
public import BookSingleSurvivalShortCodeHit
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological RegisteredSupport SeedOrigin CanonicalDefect ActualShapeLabels
open SeedAndAncestors ScaffoldClosure PriorCompetition VisitUnique DefectPaths
open ShapeCode HostFreeShape EncodedBudget PathLayout LayoutCharge ShortCodeHit
open scoped List
noncomputable section
universe u
variable {Root : Type u} [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem encoded_short_defect
    (hinit : ∀ T ∈ os, Eligible g T)
    (roots : Fin 4 → Root) (focus : Root → Finset (HostEdge g))
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (t : ℝ) (hPlan : ∀ W∈plan,∃ i : Fin 4,
      W.1=rootCall (roots i) (focus (roots i)) ∧ W.2=t ∧ Regular (physicalCall W.1))
    (hCap : fuel≤L+1) (starts : Call Root g os L→Prop)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit starts) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hO : Origin seed U G.before.state)
    (hSeed : seed ⊆ g.toFinset)
    (v₀ n d : ℕ) (uLabels : Fin v₀ → Nat) (hU : U = Finset.univ.image uLabels)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hShort : ∀ a : Address Root g os L, .enter a ∈ pre.map erase ++ [.enter q.1] →
      a.1.history.back.length+1 < d) :
    ∃ (X : Layout Root os L) (S : Skeleton v₀ X.lenStem X.lenLeft X.lenRight)
      (labels : Fin (X.lenStem+X.lenLeft+X.lenRight) → Fin n)
      (newTag : Fin (X.lenStem+X.lenLeft+X.lenRight)),
      X.r = roots S.1 ∧ X.s = roots S.2.1 ∧
      (X.stem++X.left).length < d ∧ (X.stem++X.right).length < d ∧
      pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) ∧
      pathConditions get fuel (rootCall X.s (focus X.s)) t (X.stem++X.right) ∧
      PhysicalDecodes S (fun i => physicalFocus (focus (roots i))) (fun i => (labels i).1)
        (X.stem.map Subtype.val) (X.left.map Subtype.val) (X.right.map Subtype.val) ∧
      let j := X.lenStem+X.lenLeft+X.lenRight
      let oldTag := Fin.cast (by omega : v₀+X.lenStem+X.lenLeft+X.lenRight = v₀+j) S.2.2.2
      let E := support seed
        (((X.stem++X.left)++(X.stem++X.right)).map Subtype.val)
        (labels newTag).1 (Fin.addCases uLabels (fun i => (labels i).1) oldTag)
      seed.card+2*j+1 ≤ E.card ∧ E ⊆ g.toFinset := by
  classical
  obtain ⟨P,Q,z,hP,hPre,hz,_,hBorn,hOld⟩ := short_actual_roster hinit starts row hrow pre post q hSplit hN G seed U hO
  have hChoice (W : TrialSpine plan fuel get) :
      ∃ i : Fin 4, W.start = rootCall (roots i) (focus (roots i)) ∧ W.limit = t ∧
        Regular (physicalCall W.start) := by
    exact hPlan (W.start,W.limit) W.origin
  obtain ⟨i,hi,hit,hPi⟩ := hChoice P
  obtain ⟨k,hk,hkt,hQk⟩ := hChoice Q
  have hPath (W : TrialSpine plan fuel get) (a : Fin 4)
      (hs : W.start = rootCall (roots a) (focus (roots a)))
      (hPrior : ∀ o ∈ W.addresses, o ∈ addresses P Q) : W.path.length < d := by
    have h0 := hShort q.1 (List.mem_append_right _ List.mem_cons_self)
    by_cases hm : W.path = []
    · simp [hm]; omega
    · have hN : W.addresses ≠ [] := by
        intro he
        have hLen := congrArg List.length he
        simp only [TrialSpine.addresses,ancestry_length,List.length_nil,List.length_eq_zero_iff] at hLen
        exact hm hLen
      cases hLast : W.addresses.getLast? with
      | none => exact (hN (List.getLast?_eq_none_iff.mp hLast)).elim
      | some a' =>
        have hMem := hPrior _ (BookSingleSurvival.ActualSpines.last_mem hLast)
        have hFrame : .enter a' ∈ pre.map erase ++ [.enter q.1] := by
          by_cases he : a' = q.1
          · simp [he]
          · exact List.mem_append_left _ (hPre a' hMem he)
        have hC : W.path.length ≤ L+1 := W.lengthBound.trans hCap
        have hh := root_path_length_of_last (roots a) (focus (roots a)) W.path hC a'
          (show (ancestryAddresses (rootCall (roots a) (focus (roots a))) W.path).getLast? = some a'
           from by simpa only [TrialSpine.addresses,hs] using hLast)
        exact hh ▸ hShort a' hFrame
  have hSp := hPath P i hi (fun a ha => List.mem_append_left _ ha)
  have hSq := hPath Q k hk (fun a ha => List.mem_append_right _ ha)
  obtain ⟨X,hXi,hXk,hXP,hXQ⟩ := layout_of_paths (roots i) (roots k) P.path Q.path
    (P.lengthBound.trans hCap) (Q.lengthBound.trans hCap)
  have hR' : Regular (physicalCall (rootCall (L:=L) (os:=os) (roots i) (focus (roots i)))) := hi ▸ hPi
  have hS' : Regular (physicalCall (rootCall (L:=L) (os:=os) (roots k) (focus (roots k)))) := hk ▸ hQk
  have hC1 : pathConditions get fuel (rootCall (roots i) (focus (roots i))) t (X.stem++X.left) := by
    rw [hXP,← hi]
    simpa only [hit] using P.conditions
  have hC2 : pathConditions get fuel (rootCall (roots k) (focus (roots k))) t (X.stem++X.right) := by
    rw [hXQ,← hk]
    simpa only [hkt] using Q.conditions
  have hStem : roots i = roots k ∨ X.stem = [] := by
    by_cases h : roots i = roots k
    · exact Or.inl h
    · exact Or.inr (X.hRoots (by rwa [hXi,hXk]))
  have hm : ancestryAddresses (rootCall (roots i) (focus (roots i))) (X.stem++X.left) ++
      ancestryAddresses (rootCall (roots k) (focus (roots k))) (X.stem++X.right) = addresses P Q := by
    rw [hXP,hXQ,← hi,← hk]
    rfl
  have hB (a : Address Root g os L) (ha : a ∈ addresses P Q) : z a < n ∧ ScaffoldClosure.BornOver a (z a) := by
    exact ⟨hVert a.2.1 (List.mem_toFinset.mp a.2.2) _
        (born_label_mem (hBorn a ha)),hBorn a ha⟩
  have hN' : ∃ o ∈ addresses P Q, z o = G.z := ⟨q.1,List.mem_append_left _ (BookSingleSurvival.ActualSpines.last_mem hP),hz⟩
  have hOld' : (∃ i, uLabels i = G.y) ∨ ∃ o ∈ addresses P Q, z o = G.y := by
    rcases Finset.mem_union.mp hOld with hh | hh
    · rw [hU] at hh
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hh
      exact Or.inl ⟨i,he⟩
    · obtain ⟨o,ho,he⟩ := Finset.mem_image.mp hh
      exact Or.inr ⟨o,List.mem_toFinset.mp ho,he⟩
  obtain ⟨S,labels,newTag,hiS,hkS,_,hD,hNew,hOld⟩ :=
    encode_actual_layout hinit roots focus i k uLabels X.stem X.left X.right rfl rfl rfl get fuel t
      hR' hS' hC1 hC2 hStem z G.z G.y (by rw [hm]; exact hB)
      (by rw [hm]; exact hN') (by rw [hm]; exact hOld')
  refine ⟨X,S,labels,newTag,hXi.trans (congrArg roots hiS.symm),
    hXk.trans (congrArg roots hkS.symm),hXP.symm ▸ hSp,hXQ.symm ▸ hSq,
      hXi.symm ▸ hC1,hXk.symm ▸ hC2,hD,?_⟩
  have hj := path_union_card X focus
  rw [hXi,hXk,hm] at hj
  change seed.card+2*(X.lenStem+X.lenLeft+X.lenRight)+1 ≤
      (support seed (((X.stem++X.left)++(X.stem++X.right)).map Subtype.val) _ _).card ∧ _
  dsimp only [Layout.lenStem,Layout.lenLeft,Layout.lenRight]
  rw [hNew,hOld]
  refine ⟨?_,support_sits_in_host hinit seed hSeed _ _ _ G.extra⟩
  rw [hXP,hXQ,← show (addresses P Q).toFinset.card =
    X.stem.length+X.left.length+X.right.length from hj]
  exact short_roster_support hinit starts pre post q hSplit hN G seed hO.1 P Q hP hPre


end
end JSP960.TerminalDegreeAdaptive.ManySpines

