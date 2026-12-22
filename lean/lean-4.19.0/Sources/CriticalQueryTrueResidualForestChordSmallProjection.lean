module

public import CriticalQueryTrueResidualForestChordParentProduct
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

structure ForestMarkedChart (V X : Type*) where
  parent : V→Option V
  row : V→Option X→X→ℝ

def ForestMarkedChart.factor (C : ForestMarkedChart V X) (p : Option X) (f : V→X) (i : V) : ℝ :=
  C.row i ((C.parent i).elim p (fun j=>some (f j))) (f i)

def ForestMarkedChart.contract (C : ForestMarkedChart V X) (H : Finset X) (u v : V) :
    ForestMarkedChart V X :=
  ⟨Function.update C.parent u (C.parent v),
   Function.update C.row u (fun p y=>∑ z∈H,C.row v p z*C.row u (some z) y)⟩

theorem forest_chart_factor_update_off (C : ForestMarkedChart V X)
    (p : Option X) (f : V→X) (i v : V) (z : X)
    (hi : i≠v) (hp : C.parent i≠some v) :
    C.factor p (Function.update f v z) i=C.factor p f i := by
  unfold ForestMarkedChart.factor
  rw [Function.update_of_ne hi]
  congr 1
  cases h : C.parent i with
  | none => rfl
  | some j =>
    have h' : j≠v := fun he=>hp (h.trans (congrArg some he))
    simp [Function.update_of_ne h']

theorem forest_chart_factor_update_self (C : ForestMarkedChart V X)
    (p : Option X) (f : V→X) (v : V) (z : X) (hv : C.parent v≠some v) :
    C.factor p (Function.update f v z) v =
      C.row v ((C.parent v).elim p (fun j=>some (f j))) z := by
  unfold ForestMarkedChart.factor
  rw [Function.update_self]
  congr 1
  cases h : C.parent v with
  | none => rfl
  | some j =>
    have h' : j≠v := fun he=>hv (h.trans (congrArg some he))
    simp [Function.update_of_ne h']

theorem forest_chart_contract_factor_of_ne (C : ForestMarkedChart V X) (H : Finset X)
    (p : Option X) (f : V→X) (i u v : V) (hi : i≠u) :
    (C.contract H u v).factor p f i=C.factor p f i := by
  dsimp only [ForestMarkedChart.factor,ForestMarkedChart.contract]
  rw [Function.update_of_ne hi,Function.update_of_ne hi]

theorem forest_chart_contract_factor_at (C : ForestMarkedChart V X) (H : Finset X)
    (p : Option X) (f : V→X) (u v : V) :
    (C.contract H u v).factor p f u=
      ∑ z∈H,C.row v ((C.parent v).elim p (fun j=>some (f j))) z*C.row u (some z) (f u) := by
  dsimp only [ForestMarkedChart.factor,ForestMarkedChart.contract]
  rw [Function.update_self,Function.update_self]

theorem forest_chart_leaf_projection (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (v : V) (hv : v∈S) (p : Option X) (f : V→X)
    (hNo : C.parent v≠some v) (hChild : ∀ i∈S.erase v,C.parent i≠some v)
    (hRow : ∑ z∈H,C.row v ((C.parent v).elim p (fun j=>some (f j))) z=1) :
    (∑ z∈H,∏ i∈S,C.factor p (Function.update f v z) i)=
      ∏ i∈S.erase v,C.factor p f i := by
  let W := ∏ i∈S.erase v,C.factor p f i
  have hE : ∀ z, (∏ i∈S,C.factor p (Function.update f v z) i)=
      W*C.row v ((C.parent v).elim p (fun j=>some (f j))) z := by
    intro z
    rw [←Finset.prod_erase_mul _ _ hv,forest_chart_factor_update_self C p f v z hNo]
    congr 1
    exact prod_congr rfl (fun i hi=>forest_chart_factor_update_off C p f i v z (mem_erase.mp hi).1 (hChild i hi))
  simp only [hE,←mul_sum,hRow,mul_one,W]

/-- The unary reduction is preserved at the chart level, so it can be
iterated with previously contracted path kernels. -/
theorem forest_chart_unary_projection (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (u v : V) (hu : u∈S) (hv : v∈S) (huv : u≠v)
    (p : Option X) (f : V→X) (hNo : C.parent v≠some v)
    (hParent : C.parent u=some v)
    (hChild : ∀ i∈(S.erase v).erase u,C.parent i≠some v) :
    (∑ z∈H,∏ i∈S,C.factor p (Function.update f v z) i)=
      ∏ i∈S.erase v,(C.contract H u v).factor p f i := by
  let B := (S.erase v).erase u
  have hu' : u∈S.erase v := mem_erase.mpr ⟨huv,hu⟩
  let W := ∏ i∈B,C.factor p f i
  let q := (C.parent v).elim p (fun j=>some (f j))
  have hE : ∀ z, (∏ i∈S,C.factor p (Function.update f v z) i)=
      W*(C.row v q z*C.row u (some z) (f u)) := by
    intro z
    rw [←Finset.prod_erase_mul _ _ hv,←Finset.prod_erase_mul _ _ hu',
      forest_chart_factor_update_self C p f v z hNo]
    have hF : C.factor p (Function.update f v z) u=C.row u (some z) (f u) := by
      unfold ForestMarkedChart.factor
      rw [Function.update_of_ne huv,hParent]
      simp
    rw [hF]
    have hW : (∏ i∈B,C.factor p (Function.update f v z) i)=W :=
      prod_congr rfl (fun i hi=>forest_chart_factor_update_off C p f i v z
        (mem_erase.mp (mem_erase.mp hi).2).1 (hChild i hi))
    change (∏ i∈B,C.factor p (Function.update f v z) i)*_*_ = _
    rw [hW]
    dsimp only [q]
    ring
  simp only [hE,←mul_sum]
  rw [←Finset.prod_erase_mul _ _ hu',forest_chart_contract_factor_at]
  congr 1
  exact prod_congr rfl (fun i hi=>(forest_chart_contract_factor_of_ne C H p f i u v (mem_erase.mp hi).1).symm)

def ForestMarkedChart.children (C : ForestMarkedChart V X) (S : Finset V) (i : V) : Finset V :=
  S.filter (fun j=>C.parent j=some i)

theorem forest_chart_reduced_size (C : ForestMarkedChart V X) (S M : Finset V)
    (hMin : M⊆S)
    (hBranch : ∀ i∈S, i∉M → 2≤(C.children S i).card) :
    S.card≤2*M.card := by
  classical
  let e : V ↪ Option V := ⟨some,fun _ _ h=>Option.some.inj h⟩
  have h := sum_card_fiberwise_eq_card_filter S (S.map e) C.parent
  rw [sum_map] at h
  have hUp : (∑ i∈S,(C.children S i).card)≤S.card := by
    change (∑ i∈S,(S.filter (fun j=>C.parent j=e i)).card)≤_
    rw [h]
    exact card_filter_le _ _
  have hLo : 2*(S\M).card≤∑ i∈S,(C.children S i).card := by
    calc
      _ = ∑ i∈S\M,(2:ℕ) := by simp; ring
      _ ≤ ∑ i∈S\M,(C.children S i).card := sum_le_sum (fun i hi=>hBranch i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _)
  have hs := card_sdiff_of_subset hMin
  have hm := card_le_card hMin
  omega

def ForestMarkedChart.Valid (C : ForestMarkedChart V X) (H : Finset X) (S : Finset V)
    (rank : V→ℕ) : Prop :=
  (∀ i∈S,∀ j,C.parent i=some j → j∈S∧rank j<rank i) ∧
  (∀ i∈S,∀ p : Option X,p.elim True (·∈H) → ∑ z∈H,C.row i p z=1)

theorem forest_chart_valid_erase_leaf (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (v : V) (rank : V→ℕ)
    (h : C.Valid H S rank)
    (hNoChild : ∀ i∈S.erase v,C.parent i≠some v) :
    C.Valid H (S.erase v) rank := by
  refine ⟨?_,fun i hi p hp=>h.2 i (mem_erase.mp hi).2 p hp⟩
  intro i hi j he
  obtain ⟨hj,hr⟩ := h.1 i (mem_erase.mp hi).2 j he
  exact ⟨mem_erase.mpr ⟨fun hh=>hNoChild i hi (hh ▸ he),hj⟩,hr⟩

theorem forest_chart_valid_contract (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (u v : V) (rank : V→ℕ)
    (hu : u∈S) (hv : v∈S)
    (h : C.Valid H S rank) (hParent : C.parent u=some v)
    (hNoOther : ∀ i∈(S.erase v).erase u,C.parent i≠some v) :
    (C.contract H u v).Valid H (S.erase v) rank := by
  constructor
  · intro i hi j he
    have he' : Function.update C.parent u (C.parent v) i=some j := he
    by_cases hh : i=u
    · subst i
      rw [Function.update_self] at he'
      obtain ⟨hj,hr⟩ := h.1 v hv j he'
      exact ⟨mem_erase.mpr ⟨fun h=>by subst j; omega,hj⟩,hr.trans (h.1 u hu v hParent).2⟩
    · rw [Function.update_of_ne hh] at he'
      obtain ⟨hj,hr⟩ := h.1 i (mem_erase.mp hi).2 j he'
      exact ⟨mem_erase.mpr ⟨fun h=>hNoOther i (mem_erase.mpr ⟨hh,hi⟩) (h ▸ he'),hj⟩,hr⟩
  · intro i hi p hp
    change (∑ z∈H,Function.update C.row u (fun p y=>∑ w∈H,C.row v p w*C.row u (some w) y) i p z)=1
    by_cases hh : i=u
    · subst i
      rw [Function.update_self,sum_comm]
      have hEq : (∑ w∈H,∑ z∈H,C.row v p w*C.row u (some w) z)=∑ w∈H,C.row v p w := by
        apply sum_congr rfl
        intro w hw
        rw [←mul_sum,h.2 u hu (some w) hw,mul_one]
      rw [hEq,h.2 v hv p hp]
    · rw [Function.update_of_ne hh,h.2 i (mem_erase.mp hi).2 p hp]

/-- The lists are read in order of elimination: each first item is
integrated in the innermost available sum. -/
def forestChartIntegrate (H : Finset X) :
    List V → ((V→X)→ℝ) → (V→X) → ℝ
  | [], W, f => W f
  | v::r, W, f => forestChartIntegrate H r (fun g=>∑ z∈H,W (Function.update g v z)) f

theorem forest_chart_integrate_congr (H : Finset X) (J : List V)
    (A B : (V→X)→ℝ) (h : ∀ f, (∀ i,f i∈H) → A f=B f)
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H J A f=forestChartIntegrate H J B f := by
  induction J generalizing A B with
  | nil => exact h f hf
  | cons v r ih =>
    rw [forestChartIntegrate,forestChartIntegrate]
    apply ih
    intro g hg
    apply sum_congr rfl
    intro z hz
    apply h
    intro j
    by_cases he : j=v
    · subst j
      rw [Function.update_self]
      exact hz
    · rw [Function.update_of_ne he]
      exact hg j

def forestChartWeighted (C : ForestMarkedChart V X) (S : Finset V)
    (p : Option X) (Q : (V→X)→ℝ) (f : V→X) : ℝ :=
  Q f * ∏ i∈S,C.factor p f i

/-- Exact Markov elimination of all removable unmarked vertices, until
at most twice the requested number of marks remain. Marker tests are
arbitrary functions invariant to changes at unmarked coordinates. -/
theorem forest_chart_small_mark_projection (H : Finset X) (C : ForestMarkedChart V X)
    (S M : Finset V) (r : V→ℕ) (hM : M⊆S) (hC : C.Valid H S r) :
    ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V),
      M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧
      J.Nodup ∧ J.toFinset = S\T ∧ (∀ v∈J, v∈S ∧ v∉M) ∧
      ∀ (p : Option X), p.elim True (·∈H) →
        ∀ (Q : (V→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
          ∀ f : V→X, (∀ i,f i∈H) →
            forestChartIntegrate H J (forestChartWeighted C S p Q) f =
            forestChartWeighted D T p Q f := by
  classical
  let Main := fun n : ℕ=> ∀ (C : ForestMarkedChart V X) (S : Finset V), S.card=n → M⊆S →
    C.Valid H S r → ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V),
      M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧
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
      intro C S hsize hMS hValid
      by_cases hBr : ∀ i∈S,i∉M → 2≤(C.children S i).card
      · exact ⟨C,S,[],hMS,Subset.rfl,forest_chart_reduced_size C S M hMS hBr,
          hValid,List.nodup_nil,by simp,fun _ h=>False.elim (List.not_mem_nil h),fun _ _ _ _ _ _=>rfl⟩
      · push Not at hBr
        obtain ⟨v,hv,hvM,hsmall⟩ := hBr
        have hl : (S.erase v).card<n := hsize ▸ card_erase_lt_of_mem hv
        have hnewM : M⊆S.erase v := fun u hu=>mem_erase.mpr ⟨fun he=>hvM (he ▸ hu),hMS hu⟩
        have hSelf : C.parent v≠some v := by
          intro h
          exact (Nat.lt_irrefl _) (hValid.1 v hv v h).2
        have dStep (C' : ForestMarkedChart V X) (hV : C'.Valid H (S.erase v) r)
            (hEq : ∀ (p : Option X), p.elim True (·∈H) →
              ∀ f : V→X, (∀ i,f i∈H) →
                (∑ z∈H,∏ i∈S,C.factor p (Function.update f v z) i)=
                ∏ i∈S.erase v,C'.factor p f i) :
            ∃ (D : ForestMarkedChart V X) (T : Finset V) (J : List V),
              M⊆T ∧ T⊆S ∧ T.card≤2*M.card ∧ D.Valid H T r ∧
              J.Nodup ∧ J.toFinset = S\T ∧ (∀ v∈J, v∈S ∧ v∉M) ∧
              ∀ (p : Option X), p.elim True (·∈H) →
                ∀ (Q : (V→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
                  ∀ f : V→X, (∀ i,f i∈H) →
                    forestChartIntegrate H J (forestChartWeighted C S p Q) f =
                    forestChartWeighted D T p Q f := by
          obtain ⟨D,T,J,hMT,hTS,hT,hD,hNodup,hDiff,hJ,hResult⟩ := ih _ hl C' (S.erase v) rfl hnewM hV
          have hvT : v∉T := fun h=>(mem_erase.mp (hTS h)).1 rfl
          have hvJ : v∉J := fun h=>(mem_erase.mp (hJ v h).1).1 rfl
          refine ⟨D,T,v::J,hMT,hTS.trans (erase_subset _ _),hT,hD,List.nodup_cons.mpr ⟨hvJ,hNodup⟩,?_,?_,?_⟩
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
          exact dStep (C.contract H u v) (forest_chart_valid_contract C H S u v r huS hv hValid huPar hNo)
            (fun p hp f hf=>forest_chart_unary_projection C H S u v huS hv huv p f hSelf huPar hNo)
        · have hNo : ∀ i∈S.erase v,C.parent i≠some v := by
            intro i hi he
            exact hEx ⟨i,mem_filter.mpr ⟨(mem_erase.mp hi).2,he⟩⟩
          apply dStep C (forest_chart_valid_erase_leaf C H S v r hValid hNo)
          intro p hp f hf
          apply forest_chart_leaf_projection C H S v hv p f hSelf hNo
          apply hValid.2 v hv
          cases C.parent v with
          | none => exact hp
          | some i => exact hf i
  exact hMain S.card C S rfl hM hC

section Physical
variable [DecidableEq X]

def forestPhysicalMarkedChart (H : Finset X) (G : SimpleGraph X) (t : ForestShape) :
    ForestMarkedChart (ForestPosition t) X :=
  ⟨forestPosParent t,fun i=>forestRawMarkRow H G (forestPosChildShape t i)⟩

theorem forest_physical_chart_valid (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) :
    (forestPhysicalMarkedChart H G t).Valid H univ (forestPosDepth t) := by
  classical
  constructor
  · intro i hi j h
    have hD := (forest_pos_parent_is_edge t i j h).2
    exact ⟨mem_univ _,by omega⟩
  · intro i hi p hp
    apply forest_raw_mark_row_sum H G hH
    cases p with
    | none =>
      obtain ⟨z,hz⟩ := hne
      exact ⟨z,mem_filter.mpr ⟨hz,trivial⟩⟩
    | some x => exact hH x hp

/-- Actual finite hom law, reduced to at most twice the actual named
marks, preserving all joint tests on those marks. Every omitted
coordinate is integrated exactly once. -/
theorem forest_actual_small_mark_projection (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (M : Finset (ForestPosition t)) :
    ∃ (C : ForestMarkedChart (ForestPosition t) X) (T : Finset (ForestPosition t))
        (J : List (ForestPosition t)),
      M⊆T ∧ T.card≤2*M.card ∧ C.Valid H T (forestPosDepth t) ∧
      J.Nodup ∧ J.toFinset = univ\T ∧
      ∀ (Q : (ForestPosition t→X)→ℝ), (∀ v∉M,∀ f z,Q (Function.update f v z)=Q f) →
        ∀ f : ForestPosition t→X, (∀ i,f i∈H) →
          forestChartIntegrate H J
            (fun g=>Q g*forestHomFactorWeight H G t none ((forest_labeling_positions_equiv t).symm g)) f =
          forestChartWeighted C T none Q f := by
  classical
  let A := forestPhysicalMarkedChart H G t
  obtain ⟨C,T,J,hM,_,hT,hC,hNodup,hJ,_,hRes⟩ :=
    forest_chart_small_mark_projection H A univ M (forestPosDepth t) (subset_univ _)
      (forest_physical_chart_valid H G t hne hH)
  refine ⟨C,T,J,hM,hT,hC,hNodup,hJ,?_⟩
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

end Physical
end
end JSP960.CriticalQuery.FixedSample

