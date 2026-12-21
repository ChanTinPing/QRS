module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkAnchorUnique
public import TrueFourCycleIndependentOffNativeTrueLongRootForkRimInverse
public import TrueFourCycleIndependentOffNativeTrueLongRootForkReadbackClean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

abbrev OffLongRootWheel (N a b : ℕ) := Fin (1+a+b+1) → Fin N

def offLongRootLiveLayout (N a b : ℕ) (G : Graph) (q : OffLongRootWheel N a b)
    (x s y z : ℕ) (A B : List ℕ) : Prop :=
  List.ofFn (fun i=>(q i).val)=x::offShortRootForkRim s A B ∧
  A.length=a ∧ B.length=b ∧ (x::s::A++B).Nodup ∧
  (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧
  (insert (edge y z) (offShortAliasRimPathEdges (offShortRootForkRim s A B)) ∪
     ((s::A++B).toFinset.image (edge x))) ⊆ G.toFinset

def offLongRootWheelRoster (N a b : ℕ) (G : Graph) : Finset (OffLongRootWheel N a b) := by
  classical
  exact (offShortAliasFixedLiveWheelBank N (1+a+b) false).filter
    (fun q=>∃ x s y z A B, offLongRootLiveLayout N a b G q x s y z A B)

def offLongRootWheelMatches (N a b : ℕ) (G : Graph)
    (r : DegreeGateHostMarkedObject) (q : OffLongRootWheel N a b) : Prop :=
  ∃ x s y z A B, offLongRootLiveLayout N a b G q x s y z A B ∧
    r.1=edge x s ∧ OffShortAliasRimTrace x s A r.2.1.1 ∧
      OffShortAliasRimTrace x s B r.2.1.2 ∧ faceVerts r.2.2={x,y,z}

private theorem off_long_root_allowed_all (T : Finset Offer) :
    ∀ W e p, degreeGateAllowedWord T e p W → ∀ k∈W,k.1∈T := by
  intro W
  induction W with
  | nil => simp
  | cons v W ih =>
    intro e p h k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact h.1
    · exact ih _ _ h.2.2.2.2.2 k hk

theorem off_long_root_raw_has_wheel
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (r : DegreeGateHostMarkedObject) (hr : r∈offNativeTrueLongRootForkRoster N d L a b G base)
    (hLong : L<a∨L<b) (hMin : 2≤a+b) :
    ∃ q∈offLongRootWheelRoster N a b G, offLongRootWheelMatches N a b G r q := by
  have hShort : r∈offShortTrueRootForkRoster N d (max a b) a b G base := by
    simpa only [offNativeTrueLongRootForkRoster, if_pos hLong, offNativeTrueRootForkAnyLength] using hr
  obtain ⟨x,s,y,z,A,B,q,he,hA,hB,ha,hb,hy,hz,hND,hm,hq,hList,_⟩ :=
    off_native_root_fork_readback_nodup N d (max a b) a b G base hG r hShort
  obtain ⟨hRoot,hType,_,_,_,hV,hW,_⟩ :=
    off_short_true_root_fork_roster_literal N d (max a b) a b G base r hShort
  let T := liveProposals (physicalCompleteOffers N) G
  have hM : edge y z∈G.toFinset := by
    apply off_short_actual_sigma_face_in_host N G r.2.2 hType
    apply edge_mem_faceEdges_iff.mpr
    refine ⟨?_,?_,?_⟩
    · rw [hm]; simp
    · rw [hm]; simp
    · intro h
      subst z
      have hLast (Q : List ℕ) (hy : (s::Q).getLast?=some y) :
          Q=[] ∧ y=s ∨ y∈Q := by
        cases Q with
        | nil => left; simpa [eq_comm] using hy
        | cons u Q =>
          right
          have hy' : (u::Q).getLast?=some y := by simpa using hy
          obtain ⟨hn,he⟩ := List.mem_getLast?_eq_getLast (show y∈(u::Q).getLast? by simp [hy'])
          rw [he]
          exact List.getLast_mem _
      obtain ⟨hs,hRest⟩ := List.nodup_cons.mp (List.nodup_cons.mp hND).2
      obtain ⟨_,_,hDis⟩ := List.nodup_append.mp hRest
      rcases hLast A hy with ⟨hA0,rfl⟩|hA1 <;> rcases hLast B hz with ⟨hB0,hBS⟩|hB1
      · simp [hA0,hB0] at ha hb
        omega
      · exact hs (List.mem_append_right _ hB1)
      · exact hs (List.mem_append_left _ (hBS ▸ hA1))
      · exact hDis hA1 hB1
  have hx := (List.nodup_cons.mp hND).1
  have hxA : x∉s::A := fun h=>hx (List.mem_append_left B h)
  have hxB : x∉s::B := by
    intro h
    apply hx
    rcases List.mem_cons.mp h with he | hB
    · exact List.mem_append_left B (List.mem_cons.mpr (Or.inl he))
    · exact List.mem_append_right (s::A) hB
  have hVA := off_long_root_allowed_all T _ _ _ ((degree_gate_direct_roster_spec T d r.1 none _ _).mp hV).1
  have hVB := off_long_root_allowed_all T _ _ _ ((degree_gate_direct_roster_spec T d r.1 none _ _).mp hW).1
  obtain ⟨_,_,hEdges⟩ := off_short_true_root_fork_rim_seed_live N G x s y z A B _ _
    (he ▸ hRoot) hA hB hVA hVB hxA hxB hy hz hM
  have hSpokeLists : (offShortRootForkRim s A B).toFinset=(s::A++B).toFinset := by
    ext v
    simp [offShortRootForkRim,List.mem_append, List.mem_cons,or_assoc]
  rw [hSpokeLists] at hEdges
  have hGeom : offLongRootLiveLayout N a b G q x s y z A B :=
    ⟨hList,ha,hb,hND,hy,hz,hEdges⟩
  exact ⟨q,mem_filter.mpr ⟨hq,x,s,y,z,A,B,hGeom⟩,x,s,y,z,A,B,hGeom,he.symm,hA,hB,hm⟩

theorem off_long_root_wheel_match_left_unique
    (N a b : ℕ) (G : Graph) (r : DegreeGateHostMarkedObject) (q q' : OffLongRootWheel N a b)
    (hMin : 2≤a+b) (hq : offLongRootWheelMatches N a b G r q)
    (hq' : offLongRootWheelMatches N a b G r q') :
    q=q' := by
  obtain ⟨x,s,y,z,A,B,hg,he,hA,hB,_⟩ := hq
  obtain ⟨x',s',y',z',A',B',hg',he',hA',hB',_⟩ := hq'
  have hAny : A≠[] ∨ B≠[] := by
    by_contra! h
    have h0 := hg.2.1
    have h1 := hg.2.2.1
    rw [h.1,List.length_nil] at h0
    rw [h.2,List.length_nil] at h1
    omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := off_native_root_trace_layout_unique x s x' s' A B A' B' _ _
    (he.symm.trans he') hA hB hA' hB' hAny hg.2.2.2.1 hg'.2.2.2.1
  have hL := hg.1.trans hg'.1.symm
  funext i
  apply Fin.ext
  have h := congrArg (fun L : List ℕ => L[i.val]?) hL
  simp only [List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq] at h
  exact h

theorem off_long_root_wheel_has_unique_raw
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (hLong : L<a∨L<b) (hMin : 2≤a+b) (hAd : a<d) (hBd : b<d)
    (q : OffLongRootWheel N a b) (hq : q∈offLongRootWheelRoster N a b G) :
    ∃! r, r∈offNativeTrueLongRootForkRoster N d L a b G base ∧
      offLongRootWheelMatches N a b G r q := by
  obtain ⟨x,s,y,z,A,B,hGeom⟩ := (mem_filter.mp hq).2
  have hLayout := hGeom
  obtain ⟨hList,ha,hb,hND,hy,hz,hHost⟩ := hLayout
  have hSeam : edge y z∈G.toFinset := hHost (mem_union_left _ (mem_insert_self _ _))
  have hRim : offShortAliasRimPathEdges (offShortRootForkRim s A B)⊆G.toFinset :=
    by intro e he; exact hHost (mem_union_left _ (mem_insert_of_mem he))
  have hStars : (s::A++B).toFinset.image (edge x)⊆G.toFinset :=
    by intro e he; exact hHost (mem_union_right _ he)
  have hyz : y≠z := by
    intro h
    subst z
    have hx := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hSeam))).1
    simp [edge] at hx
  have hEx := off_native_true_long_root_exact_clean_graft N d L G base hG x s y z A B hND
    (by omega) (by simpa only [ha,hb] using hLong) hy hz hyz hStars hRim hSeam (by omega) (by omega)
  simp only [ha,hb] at hEx
  obtain ⟨r,⟨hr,he,hA,hB,hm⟩,hUniq⟩ := hEx
  refine ⟨r,⟨hr,x,s,y,z,A,B,hGeom,he,hA,hB,hm⟩,?_⟩
  rintro r' ⟨hr',x',s',y',z',A',B',hg',he',hA',hB',hm'⟩
  have hPair := List.cons.inj (hList.symm.trans hg'.1)
  obtain ⟨hs',hAA',hBB'⟩ := off_short_true_root_fork_rim_injective s s' A B A' B'
    (ha.trans hg'.2.1.symm) hPair.2
  have hx' := hPair.1
  subst x'
  subst s'
  subst A'
  subst B'
  have hy' : y=y' := Option.some.inj (hy.symm.trans hg'.2.2.2.2.1)
  have hz' : z=z' := Option.some.inj (hz.symm.trans hg'.2.2.2.2.2.1)
  subst y'
  subst z'
  exact hUniq r' ⟨hr',he',hA',hB',hm'⟩

/-- Preserve every original ordered item and all its weights. The weight
may use the live host, the original root, and the decoded actual rim. -/
theorem off_long_root_wheel_weighted_exact
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (hLong : L<a∨L<b) (hMin : 2≤a+b) (hAd : a<d) (hBd : b<d)
    (F : DegreeGateHostMarkedObject → ℝ) (W : OffLongRootWheel N a b → ℝ)
    (hWeight : ∀ r∈offNativeTrueLongRootForkRoster N d L a b G base,
      ∀ q∈offLongRootWheelRoster N a b G, offLongRootWheelMatches N a b G r q→F r=W q) :
    (∑ r∈offNativeTrueLongRootForkRoster N d L a b G base,F r) =
      ∑ q∈offLongRootWheelRoster N a b G,W q := by
  classical
  let f (r) (hr) := Classical.choose (off_long_root_raw_has_wheel N d L a b G base hG r hr hLong hMin)
  let g (q) (hq) := Classical.choose (off_long_root_wheel_has_unique_raw N d L a b G base hG hLong hMin hAd hBd q hq)
  have hf (r) (hr) := Classical.choose_spec (off_long_root_raw_has_wheel N d L a b G base hG r hr hLong hMin)
  have hg (q) (hq) := Classical.choose_spec (off_long_root_wheel_has_unique_raw N d L a b G base hG hLong hMin hAd hBd q hq)
  refine Finset.sum_bij' f g (fun r hr=>(hf r hr).1) (fun q hq=>(hg q hq).1.1) ?_ ?_ ?_
  · intro r hr
    exact ((hg (f r hr) (hf r hr).1).2 r ⟨hr,(hf r hr).2⟩).symm
  · intro q hq
    exact off_long_root_wheel_match_left_unique N a b G (g q hq) _ _ hMin
      (hf (g q hq) (hg q hq).1.1).2 (hg q hq).1.2
  · intro r hr
    exact hWeight r hr (f r hr) (hf r hr).1 (hf r hr).2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
