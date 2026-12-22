module

public import CriticalQueryTrueResidualForestChordSmallProjection
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def forestChartChain (A : ForestMarkedChart V X) : Option V→List V→Option V→Prop
  | p, [], q => p=q
  | p, v::s, q => A.parent v=p ∧ forestChartChain A (some v) s q

omit [DecidableEq V] in
theorem forest_chart_chain_append (A : ForestMarkedChart V X)
    (p q r : Option V) (s t : List V)
    (hs : forestChartChain A p s q) (ht : forestChartChain A q t r) :
    forestChartChain A p (s++t) r := by
  induction s generalizing p with
  | nil =>
    have he : p=q := hs
    subst q
    exact ht
  | cons v s ih =>
    exact ⟨hs.1,ih (some v) hs.2⟩

omit [DecidableEq V] in
theorem forest_chart_chain_terminal_mem (A : ForestMarkedChart V X) (p : Option V)
    (s : List V) (i : V) (hs : s≠[])
    (h : forestChartChain A p s (some i)) : i∈s := by
  induction s generalizing p with
  | nil => exact False.elim (hs rfl)
  | cons v s ih =>
    by_cases he : s=[]
    · subst s
      have hh : some v=some i := h.2
      exact List.mem_cons.mpr (Or.inl (Option.some.inj hh).symm)
    · exact List.mem_cons.mpr (Or.inr (ih (some v) he h.2))

def forestChartPathRow (A : ForestMarkedChart V X) (H : Finset X) :
    List V→Option X→X→ℝ
  | [], _, _ => 0
  | [v], p, y => A.row v p y
  | v::(w::s), p, y =>
    ∑ z∈H,A.row v p z*forestChartPathRow A H (w::s) (some z) y
termination_by l=>l.length

omit [DecidableEq V] in
theorem forest_chart_path_row_append (A : ForestMarkedChart V X) (H : Finset X)
    (s t : List V) (hs : s≠[]) (ht : t≠[]) (p : Option X) (y : X) :
    forestChartPathRow A H (s++t) p y =
      ∑ z∈H,forestChartPathRow A H s p z*forestChartPathRow A H t (some z) y := by
  induction s generalizing p y with
  | nil => exact False.elim (hs rfl)
  | cons v s ih =>
    cases t with
    | nil => exact False.elim (ht rfl)
    | cons w t =>
      cases s with
      | nil => simp only [List.cons_append,List.nil_append,forestChartPathRow]
      | cons u s =>
        simp only [List.cons_append,forestChartPathRow]
        have hh : ∀ z,forestChartPathRow A H (u::(s++w::t)) (some z) y =
            ∑ x∈H,forestChartPathRow A H (u::s) (some z) x*forestChartPathRow A H (w::t) (some x) y :=
          fun z=>ih (List.cons_ne_nil u s) (some z) y
        simp only [hh,mul_sum,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl (fun x hx=>sum_congr rfl (fun z hz=>?_))
        ring

def ForestMarkedChart.Traces (A C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (w : V→List V) : Prop :=
  (∀ i∈S, (w i).Nodup ∧ w i≠[] ∧ forestChartChain A (C.parent i) (w i) (some i) ∧
    ∀ p y,C.row i p y=forestChartPathRow A H (w i) p y) ∧
  (∀ i∈S,∀ j∈S,i≠j → List.Disjoint (w i) (w j))

omit [DecidableEq V] in
theorem forest_chart_traces_initial (A : ForestMarkedChart V X) (H : Finset X) (S : Finset V) :
    A.Traces A H S (fun i=>[i]) := by
  constructor
  · intro i hi
    refine ⟨by simp,by simp,⟨rfl,rfl⟩,?_⟩
    intro p y
    rw [forestChartPathRow]
  · intro i hi j hj hij z hz h
    exact hij ((List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp h))

theorem forest_chart_traces_leaf (A C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (w : V→List V) (v : V) (h : A.Traces C H S w) :
    A.Traces C H (S.erase v) w := by
  exact ⟨fun i hi=>h.1 i (mem_erase.mp hi).2,fun i hi j hj hne=>h.2 i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 hne⟩

theorem forest_chart_traces_contract (A C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (w : V→List V) (u v : V)
    (hu : u∈S) (hv : v∈S) (huv : u≠v)
    (hp : C.parent u=some v)
    (h : A.Traces C H S w) :
    A.Traces (C.contract H u v) H (S.erase v) (Function.update w u (w v++w u)) := by
  classical
  constructor
  · intro i hi
    by_cases he : i=u
    · subst i
      have hV := h.1 v hv
      have hU := h.1 u hu
      dsimp only [ForestMarkedChart.contract]
      rw [Function.update_self,Function.update_self]
      refine ⟨List.nodup_append.mpr ⟨hV.1,hU.1,fun a ha b hb hab => h.2 v hv u hu huv.symm ha (hab.symm ▸ hb)⟩,?_,?_,?_⟩
      · exact fun he=>hV.2.1 (List.append_eq_nil_iff.mp he).1
      · apply forest_chart_chain_append A _ (some v) _
        · exact hV.2.2.1
        · simpa only [hp] using hU.2.2.1
      · intro p y
        rw [Function.update_self,forest_chart_path_row_append A H _ _ hV.2.1 hU.2.1]
        exact sum_congr rfl (fun z hz=>by rw [hV.2.2.2,hU.2.2.2])
    · dsimp only [ForestMarkedChart.contract]
      rw [Function.update_of_ne he,Function.update_of_ne he,Function.update_of_ne he]
      exact h.1 i (mem_erase.mp hi).2
  · intro i hi j hj hij
    by_cases he : i=u
    · subst i
      rw [Function.update_self,Function.update_of_ne hij.symm]
      intro z hz hz'
      rcases List.mem_append.mp hz with hz|hz
      · exact h.2 v hv j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm hz hz'
      · exact h.2 u hu j (mem_erase.mp hj).2 hij hz hz'
    · by_cases he' : j=u
      · subst j
        rw [Function.update_of_ne he,Function.update_self]
        intro z hz hz'
        rcases List.mem_append.mp hz' with hz'|hz'
        · exact h.2 i (mem_erase.mp hi).2 v hv (mem_erase.mp hi).1 hz hz'
        · exact h.2 i (mem_erase.mp hi).2 u hu hij hz hz'
      · rw [Function.update_of_ne he,Function.update_of_ne he']
        exact h.2 i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 hij

theorem forest_chart_small_mark_projection_traces (H : Finset X) (A C : ForestMarkedChart V X)
    (S M : Finset V) (r : V→ℕ) (w : V→List V) (hM : M⊆S) (hC : C.Valid H S r)
    (hTrace : A.Traces C H S w) :
    ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V) (w' : V→List V),
      M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧ A.Traces D H T w' ∧
      J.Nodup ∧ J.toFinset = S\T ∧ (∀ v∈J, v∈S ∧ v∉M) ∧
      ∀ (p : Option X), p.elim True (·∈H) →
        ∀ (Q : (V→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
          ∀ f : V→X, (∀ i,f i∈H) →
            forestChartIntegrate H J (forestChartWeighted C S p Q) f =
            forestChartWeighted D T p Q f := by
  classical
  let Main := fun n : ℕ=> ∀ (C : ForestMarkedChart V X) (S : Finset V) (w : V→List V), S.card=n → M⊆S →
    C.Valid H S r → A.Traces C H S w → ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V) (w' : V→List V),
      M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧ A.Traces D H T w' ∧
      J.Nodup ∧ J.toFinset = S\T ∧ (∀ v∈J, v∈S ∧ v∉M) ∧
      ∀ (p : Option X), p.elim True (·∈H) →
        ∀ (Q : (V→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
          ∀ f : V→X, (∀ i,f i∈H) →
            forestChartIntegrate H J (forestChartWeighted C S p Q) f =
            forestChartWeighted D T p Q f
  have hMain : ∀ n, Main n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      dsimp only [Main]
      intro C S w hsize hMS hValid hTrace
      by_cases hBr : ∀ i∈S,i∉M → 2≤(C.children S i).card
      · exact ⟨C,S,[],w,hMS,Subset.rfl,forest_chart_reduced_size C S M hMS hBr,
          hValid,hTrace,List.nodup_nil,by simp,fun _ h=>False.elim (List.not_mem_nil h),fun _ _ _ _ _ _=>rfl⟩
      · push Not at hBr
        obtain ⟨v,hv,hvM,hsmall⟩ := hBr
        have hl : (S.erase v).card<n := hsize ▸ card_erase_lt_of_mem hv
        have hnewM : M⊆S.erase v := fun u hu=>mem_erase.mpr ⟨fun he=>hvM (he ▸ hu),hMS hu⟩
        have hSelf : C.parent v≠some v := by
          intro h
          exact (Nat.lt_irrefl _) (hValid.1 v hv v h).2
        have dStep (C' : ForestMarkedChart V X) (w' : V→List V) (hV : C'.Valid H (S.erase v) r)
            (hTrace' : A.Traces C' H (S.erase v) w')
            (hEq : ∀ (p : Option X), p.elim True (·∈H) →
              ∀ f : V→X, (∀ i,f i∈H) →
                (∑ z∈H,∏ i∈S,C.factor p (Function.update f v z) i)=
                ∏ i∈S.erase v,C'.factor p f i) :
            ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V) (w' : V→List V),
              M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧ A.Traces D H T w' ∧
              J.Nodup ∧ J.toFinset = S\T ∧ (∀ v∈J, v∈S ∧ v∉M) ∧
              ∀ (p : Option X), p.elim True (·∈H) →
                ∀ (Q : (V→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
                  ∀ f : V→X, (∀ i,f i∈H) →
                    forestChartIntegrate H J (forestChartWeighted C S p Q) f =
                    forestChartWeighted D T p Q f := by
          obtain ⟨D,T,J,wFinal,hMT,hTS,hT,hD,hFinalTrace,hNodup,hDiff,hJ,hResult⟩ := ih _ hl C' (S.erase v) w' rfl hnewM hV hTrace'
          have hvT : v∉T := fun h=>(mem_erase.mp (hTS h)).1 rfl
          have hvJ : v∉J := fun h=>(mem_erase.mp (hJ v h).1).1 rfl
          refine ⟨D,T,v::J,wFinal,hMT,hTS.trans (erase_subset _ _),hT,hD,hFinalTrace,List.nodup_cons.mpr ⟨hvJ,hNodup⟩,?_,?_,?_⟩
          · ext w
            simp only [List.toFinset_cons,hDiff,mem_insert,mem_sdiff,mem_erase]
            by_cases he : w=v <;> simp [he,hv,hvT]
          · intro w hw
            rcases List.mem_cons.mp hw with rfl|hw
            · exact ⟨hv,hvM⟩
            · exact ⟨(mem_erase.mp (hJ w hw).1).2,(hJ w hw).2⟩
          · intro p hp Q hQ f hf
            rw [forestChartIntegrate,←hResult p hp Q hQ f hf]
            apply forest_chart_integrate_congr H J _ _ _ f hf
            intro g hg
            unfold forestChartWeighted
            simp only [hQ v hvM,←mul_sum,hEq p hp g hg]
        by_cases hEx : (C.children S v).Nonempty
        · obtain ⟨u,hu⟩ := hEx
          obtain ⟨huS,huPar⟩ := mem_filter.mp hu
          have huv : u≠v := fun h=>hSelf (h ▸ huPar)
          have hNo : ∀ i∈(S.erase v).erase u,C.parent i≠some v := by
            intro i hi h
            have hiS : i∈S := (mem_erase.mp (mem_erase.mp hi).2).2
            have hSame := (card_le_one.mp (by omega : (C.children S v).card≤1)) i
              (mem_filter.mpr ⟨hiS,h⟩) u hu
            exact (mem_erase.mp hi).1 hSame
          exact dStep (C.contract H u v) (Function.update w u (w v++w u))
            (forest_chart_valid_contract C H S u v r huS hv hValid huPar hNo)
            (forest_chart_traces_contract A C H S w u v huS hv huv huPar hTrace)
            (fun p hp f hf=>forest_chart_unary_projection C H S u v huS hv huv p f hSelf huPar hNo)
        · have hNo : ∀ i∈S.erase v,C.parent i≠some v := by
            intro i hi he
            exact hEx ⟨i,mem_filter.mpr ⟨(mem_erase.mp hi).2,he⟩⟩
          apply dStep C w (forest_chart_valid_erase_leaf C H S v r hValid hNo)
            (forest_chart_traces_leaf A C H S w v hTrace)
          intro p hp f hf
          apply forest_chart_leaf_projection C H S v hv p f hSelf hNo
          apply hValid.2 v hv
          cases C.parent v with
          | none => exact hp
          | some i => exact hf i
  exact hMain S.card C S w rfl hM hC hTrace

omit [DecidableEq V] in
theorem forest_chart_chain_snoc (A : ForestMarkedChart V X) (p q : Option V)
    (s : List V) (v : V) :
    forestChartChain A p (s++[v]) q ↔ forestChartChain A p s (A.parent v) ∧ q=some v := by
  induction s generalizing p with
  | nil =>
    change (A.parent v=p ∧ some v=q) ↔ p=A.parent v ∧ q=some v
    exact ⟨fun h=>⟨h.1.symm,h.2.symm⟩,fun h=>⟨h.1.symm,h.2.symm⟩⟩
  | cons w s ih =>
    change (A.parent w=p ∧ forestChartChain A (some w) (s++[v]) q) ↔
      (A.parent w=p ∧ forestChartChain A (some w) s (A.parent v)) ∧ q=some v
    rw [ih,and_assoc]

omit [DecidableEq V] in
theorem forest_chart_chain_unique_from_end (A : ForestMarkedChart V X) (s t : List V)
    (he : s.length=t.length) (p p' q : Option V)
    (hs : forestChartChain A p s q) (ht : forestChartChain A p' t q) :
    p=p' ∧ s=t := by
  induction s using List.reverseRecOn generalizing t p p' q with
  | nil =>
    have hz : t=[] := List.length_eq_zero_iff.mp he.symm
    subst t
    exact ⟨(show p=q from hs).trans (show p'=q from ht).symm,rfl⟩
  | append_singleton s v ih =>
    cases t using List.reverseRecOn with
    | nil =>
      simp at he
    | append_singleton t w =>
      obtain ⟨hs,hv⟩ := (forest_chart_chain_snoc A p q s v).mp hs
      obtain ⟨ht,hw⟩ := (forest_chart_chain_snoc A p' q t w).mp ht
      have hvw := Option.some.inj (hv.symm.trans hw)
      subst w
      have hl : s.length=t.length := by simpa using he
      obtain ⟨hp,hst⟩ := ih t hl p p' (A.parent v) hs ht
      exact ⟨hp,congrArg (·++[v]) hst⟩

section Physical
variable [DecidableEq X]

def forestChartDepth (t : ForestShape) (p : Option (ForestPosition t)) : ℕ :=
  p.elim 0 (fun i=>forestPosDepth t i+1)

theorem forest_mark_root_depth_zero (t : ForestShape) (i : ForestPosition t)
    (h : forestPosRoot t i) : forestPosDepth t i=0 := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · rfl
    · exact False.elim h
    · exact hs i h

theorem forest_actual_trace_length (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p q : Option (ForestPosition t)) (l : List (ForestPosition t))
    (h : forestChartChain (forestPhysicalMarkedChart H G t) p l q) :
    forestChartDepth t q=forestChartDepth t p+l.length := by
  induction l generalizing p with
  | nil =>
    have h' : p=q := h
    simp [h']
  | cons v l ih =>
    have hParent : forestPosParent t v=p := h.1
    have hs : forestChartDepth t (some v)=forestChartDepth t p+1 := by
      cases p with
      | none =>
        have hR := (forest_pos_parent_none_iff t v).mp hParent
        simp [forestChartDepth,forest_mark_root_depth_zero t v hR]
      | some w =>
        have he := (forest_pos_parent_is_edge t v w hParent).2
        simp [forestChartDepth,he]
    rw [ih (some v) h.2,hs,List.length_cons]
    omega

theorem forest_mark_ancestor_depth (t : ForestShape) (i : ForestPosition t) (k : ℕ)
    (hk : k≤forestPosDepth t i) : forestPosDepth t (forestMarkAncestor t i k)=k := by
  induction t generalizing k with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · change k≤0 at hk
      have hk0 : k=0 := by omega
      subst k
      rfl
    · cases k with
      | zero => rfl
      | succ k =>
        change k+1≤forestPosDepth c i+1 at hk
        exact congrArg (·+1) (hc i k (by omega))
    · exact hs i k hk

theorem forest_mark_ancestor_parent (t : ForestShape) (i : ForestPosition t) (k : ℕ)
    (hk : k<forestPosDepth t i) :
    forestPosParent t (forestMarkAncestor t i (k+1))=some (forestMarkAncestor t i k) := by
  have h := (forest_pos_adj_iff_parent t _ _).mp (forest_mark_ancestors_adj t i k hk)
  rcases h with h|h
  · have he := (forest_pos_parent_is_edge t _ _ h).2
    rw [forest_mark_ancestor_depth t i k hk.le,forest_mark_ancestor_depth t i (k+1) (by omega)] at he
    omega
  · exact h

def forestMarkSegment (t : ForestShape) (i : ForestPosition t) (s : ℕ) :
    ℕ→List (ForestPosition t)
  | 0 => []
  | k+1 => forestMarkSegment t i s k++[forestMarkAncestor t i (s+(k+1))]

theorem forest_mark_segment_length (t : ForestShape) (i : ForestPosition t) (s k : ℕ) :
    (forestMarkSegment t i s k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [forestMarkSegment,ih]

theorem forest_mark_segment_chain (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (i : ForestPosition t) (s k : ℕ) (hk : s+k≤forestPosDepth t i) :
    forestChartChain (forestPhysicalMarkedChart H G t) (some (forestMarkAncestor t i s))
      (forestMarkSegment t i s k) (some (forestMarkAncestor t i (s+k))) := by
  induction k with
  | zero => exact congrArg some (by rw [Nat.add_zero])
  | succ k ih =>
    rw [forestMarkSegment,forest_chart_chain_snoc]
    have he := forest_mark_ancestor_parent t i (s+k) (by omega)
    change forestChartChain (forestPhysicalMarkedChart H G t) (some (forestMarkAncestor t i s))
      (forestMarkSegment t i s k) (forestPosParent t (forestMarkAncestor t i (s+(k+1)))) ∧
      some (forestMarkAncestor t i (s+(k+1)))=some (forestMarkAncestor t i (s+(k+1)))
    rw [show s+(k+1)=s+k+1 from by omega,he]
    exact ⟨ih (by omega),rfl⟩

/-- Every trace of a compressed nonroot edge is literally the original
ordered ancestor segment terminating at its recipient. -/
theorem forest_actual_trace_segment (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (i a : ForestPosition t) (l : List (ForestPosition t))
    (h : forestChartChain (forestPhysicalMarkedChart H G t) (some a) l (some i)) :
    a=forestMarkAncestor t i (forestPosDepth t a) ∧
    l=forestMarkSegment t i (forestPosDepth t a) l.length := by
  have hd := forest_actual_trace_length H G t (some a) (some i) l h
  change forestPosDepth t i+1=forestPosDepth t a+1+l.length at hd
  have hLen : forestPosDepth t a+l.length=forestPosDepth t i := by omega
  have hSeg := forest_mark_segment_chain H G t i (forestPosDepth t a) l.length hLen.le
  rw [hLen,forest_mark_ancestor_last] at hSeg
  obtain ⟨ha,hl⟩ := forest_chart_chain_unique_from_end _ l _ (forest_mark_segment_length _ _ _ _).symm
    _ _ (some i) h hSeg
  exact ⟨Option.some.inj ha,hl⟩

theorem forest_actual_small_mark_projection_traces (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (M : Finset (ForestPosition t)) :
    ∃ (C : ForestMarkedChart (ForestPosition t) X) (T : Finset (ForestPosition t))
        (J : List (ForestPosition t)) (w : ForestPosition t→List (ForestPosition t)),
      M⊆T ∧ T.card≤2*M.card ∧ C.Valid H T (forestPosDepth t) ∧ (forestPhysicalMarkedChart H G t).Traces C H T w ∧
      J.Nodup ∧ J.toFinset = univ\T ∧
      ∀ (Q : (ForestPosition t→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
        ∀ f : ForestPosition t→X, (∀ i,f i∈H) →
          forestChartIntegrate H J
            (fun g=>Q g*forestHomFactorWeight H G t none ((forest_labeling_positions_equiv t).symm g)) f =
          forestChartWeighted C T none Q f := by
  classical
  let A := forestPhysicalMarkedChart H G t
  obtain ⟨C,T,J,w,hM,_,hT,hC,hTrace,hNodup,hJ,_,hRes⟩ :=
    forest_chart_small_mark_projection_traces H A A univ M (forestPosDepth t) (fun i=>[i]) (subset_univ _)
      (forest_physical_chart_valid H G t hne hH)
      (forest_chart_traces_initial A H univ)
  refine ⟨C,T,J,w,hM,hT,hC,hTrace,hNodup,hJ,?_⟩
  intro Q hQ f hf
  rw [←hRes none trivial Q hQ f hf]
  apply forest_chart_integrate_congr H J _ _ _ f hf
  intro g hg
  unfold forestChartWeighted
  congr 1
  let E := forest_labeling_positions_equiv (X:=X) t
  have He := E.apply_symm_apply g
  have he : forestPosLabel t (E.symm g)=g := by
    funext i
    rw [←forest_labeling_positions_apply]
    exact congrFun He i
  rw [forest_hom_factor_positions]
  unfold forestPosParentLabel
  change (∏ i : ForestPosition t, forestRawMarkRow H G (forestPosChildShape t i)
    ((forestPosParent t i).elim none (fun j=>some (forestPosLabel t (E.symm g) j)))
    (forestPosLabel t (E.symm g) i)) = _
  rw [he]
  rfl

theorem forest_mark_step_child_shape (t : ForestShape) (i : ForestPosition t) (j : ℕ)
    (hj : j<(forestMarkSteps t i).length) :
    (forestMarkSteps t i)[j]?=some (forestPosChildShape t (forestMarkAncestor t i j)) := by
  induction t generalizing j with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · change j<([c] : List ForestShape).length at hj
      have hj0 : j=0 := by simp at hj; omega
      subst j
      rfl
    · cases j with
      | zero => rfl
      | succ j =>
        change j+1<(c::forestMarkSteps c i).length at hj
        exact hc i j (by simpa using hj)
    · exact hs i j hj

theorem forest_mark_segment_at (t : ForestShape) (i : ForestPosition t) (s k j : ℕ)
    (hj : j<k) :
    (forestMarkSegment t i s k)[j]?=some (forestMarkAncestor t i (s+(j+1))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hl : j<k
    · rw [forestMarkSegment,List.getElem?_append_left (by simpa [forest_mark_segment_length]),
        ih hl]
    · have he : j=k := by omega
      subst j
      rw [forestMarkSegment,List.getElem?_append_right (by simp [forest_mark_segment_length]),
        forest_mark_segment_length,Nat.sub_self]
      rfl

theorem forest_actual_trace_raw_eval (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (l : List (ForestPosition t)) (p : Option X) (y : X) :
    forestChartPathRow (forestPhysicalMarkedChart H G t) H l p y =
      forestRawMarkEval H G p y (l.map (forestPosChildShape t)) := by
  classical
  induction l generalizing p y with
  | nil => rw [forestChartPathRow,List.map_nil,forestRawMarkEval]
  | cons v l ih =>
    cases l with
    | nil => simp [forestChartPathRow,forestRawMarkEval,forestPhysicalMarkedChart]
    | cons u l =>
      rw [List.map_cons,List.map_cons,forestChartPathRow,forestRawMarkEval]
      let f := fun z=>forestRawMarkRow H G (forestPosChildShape t v) p z *
        forestRawMarkEval H G (some z) y ((u::l).map (forestPosChildShape t))
      have he : (∑ z∈H,forestRawMarkRow H G (forestPosChildShape t v) p z *
          forestChartPathRow (forestPhysicalMarkedChart H G t) H (u::l) (some z) y)=∑ z∈H,f z :=
        sum_congr rfl (fun z hz=>by rw [ih (some z) y])
      change (∑ z∈H,forestRawMarkRow H G (forestPosChildShape t v) p z *
          forestChartPathRow (forestPhysicalMarkedChart H G t) H (u::l) (some z) y)=
        ∑ z∈forestAllowed H G p,f z
      rw [he]
      symm
      apply sum_subset (show forestAllowed H G p⊆H from fun z hz=>(mem_filter.mp hz).1)
      intro z hz hn
      dsimp [f]
      rw [forest_raw_mark_row_zero H G p (forestPosChildShape t v) z hn,zero_mul]

theorem forest_actual_trace_kernel (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (i a : ForestPosition t) (l : List (ForestPosition t)) (hl : l≠[])
    (h : forestChartChain (forestPhysicalMarkedChart H G t) (some a) l (some i))
    (x y : X) (hx : x∈H) (hy : y∈H)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    let s := forestPosDepth t a
    let k := l.length
    let P := fun j=>forestPhysicalAncestorKernel H G D t i (s+(k-(j+1)))
    forestChartPathRow (forestPhysicalMarkedChart H G t) H l (some x) y =
      forestPathEval H P (forestPoint y) k x := by
  dsimp only
  let s := forestPosDepth t a
  let k := l.length
  let m := l.map (forestPosChildShape t)
  let P := fun j=>forestPhysicalAncestorKernel H G D t i (s+(k-(j+1)))
  have hLen := forest_actual_trace_length H G t (some a) (some i) l h
  change forestPosDepth t i+1=s+1+k at hLen
  have hSeg := (forest_actual_trace_segment H G t i a l h).2
  have hM : m.length=k := List.length_map _
  have hm : m≠[] := by
    intro hh
    have he : k=0 := by rw [←hM,hh,List.length_nil]
    exact hl (List.length_eq_zero_iff.mp he)
  rw [forest_actual_trace_raw_eval H G t l (some x) y]
  change forestRawMarkEval H G (some x) y m = forestPathEval H P (forestPoint y) k x
  rw [forest_raw_mark_eval_physical H G D m hm x y hx hy hD hN hd hav,
    congrFun (forest_physical_mark_eval_index H G D y m) x,hM]
  apply congrFun
  apply forest_path_eval_prefix_congr
  intro j hj
  let r := k-1-j
  have hr : r<k := by dsimp [r]; omega
  have hInd : s+(r+1)<(forestMarkSteps t i).length := by
    rw [forest_mark_steps_length]
    omega
  have he : m.reverse[j]?=some (forestPosChildShape t (forestMarkAncestor t i (s+(r+1)))) := by
    rw [List.getElem?_reverse (by rw [hM]; exact hj),hM]
    change (l.map (forestPosChildShape t))[r]?=_
    rw [List.getElem?_map,hSeg,forest_mark_segment_at _ _ _ _ _ hr]
    rfl
  have he' : forestAncestorBranch t i (s+(k-(j+1)))=forestPosChildShape t (forestMarkAncestor t i (s+(r+1))) := by
    unfold forestAncestorBranch
    rw [show s+(k-(j+1))+1=s+(r+1) from by dsimp [r]; omega,
      forest_mark_step_child_shape t i (s+(r+1)) hInd]
    rfl
  change forestPhysicalMarkKernel H G D (m.reverse[j]?.getD .nil)=P j
  rw [he]
  change _=forestPhysicalMarkKernel H G D (forestAncestorBranch t i (s+(k-(j+1))))
  rw [he']
  rfl

variable [Fintype X]

/-- A nonroot factor in the compressed actual tree is the original path
kernel, with quantitatively relative receiver-marginal replacement. -/
theorem forest_actual_traced_row_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (T : Finset (ForestPosition (ForestTop c))) (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (i a : ForestPosition (ForestTop c)) (hi : i∈T) (ha : C.parent i=some a) (hL : L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let u := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := forestMarkProb H G (ForestTop c) none i y
    (∀ g : X→ℝ,forestL2 H u (forestKernelApply H (fun x y=>P x y-u y) g)≤ω*forestL2 H u g) →
    |C.row i (some x) y / μ-1|≤2*(H.card:ℝ)*(4352*ω)^L := by
  dsimp only
  intro hOp
  obtain ⟨hdp,hn,hChain,hRow⟩ := hTrace.1 i hi
  rw [ha] at hChain
  let s := forestPosDepth (ForestTop c) a
  let k := (w i).length
  have hLen := forest_actual_trace_length H G (ForestTop c) (some a) (some i) (w i) hChain
  change forestPosDepth (ForestTop c) i+1=s+1+k at hLen
  have hk : s+k<(forestMarkSteps (ForestTop c) i).length := by
    rw [forest_mark_steps_length]
    omega
  rw [hRow,forest_actual_trace_kernel H G D (ForestTop c) i a (w i) hn hChain x y hx hy hD hN hd hav]
  have hr := forest_actual_ancestor_endpoint_relative H G D c b i s k hk hc hD hN hd hav
    hdeg hbranch ω hω hω1 x y hx hy hOp
  have he : s+(k-0)=forestPosDepth (ForestTop c) i := by omega
  change |_ /forestAncestorMarginal H G (ForestTop c) none i (s+(k-0)) y-1|≤_ at hr
  rw [he,forestAncestorMarginal,forest_mark_ancestor_last] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) hω' hL) (by positivity))

end Physical
end
end JSP960.CriticalQuery.FixedSample

