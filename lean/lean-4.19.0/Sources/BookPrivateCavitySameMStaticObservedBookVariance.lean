module

public import BookPrivateCavitySameMStaticObservedGlobalGate
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev StaticOrderedRoot (V : Type*) := {p : V×V // p.1≠p.2}

def staticRootNeighborType (A : V→V→Bool) (p : StaticOrderedRoot V) :=
  {z : V // A p.1.1 z=true ∧ A p.1.2 z=true}

instance (A : V→V→Bool) (p : StaticOrderedRoot V) :
    Fintype (staticRootNeighborType A p) := Subtype.fintype _

def staticLabelledBook (A : V→V→Bool) (j : ℕ) :=
  {e : (Bool⊕Fin j)↪V // ∀ (r : Bool) (t : Fin j),A (e (.inl r)) (e (.inr t))=true}

noncomputable instance (A : V→V→Bool) (j : ℕ) :
    Fintype (staticLabelledBook A j) := by
  classical
  exact Subtype.fintype _

noncomputable def staticLabelledBook_equiv (A : V→V→Bool) (hLoop : ∀ x,A x x=false) (j : ℕ) :
    staticLabelledBook A j ≃ Σ p : StaticOrderedRoot V,(Fin j↪staticRootNeighborType A p) where
  toFun e :=
    ⟨⟨(e.1 (.inl true),e.1 (.inl false)),fun hh=>by
        have he := e.1.injective hh
        cases he⟩,
      ⟨fun t=>⟨e.1 (.inr t),e.2 true t,e.2 false t⟩,fun a b hh=>by
        have he := e.1.injective (congrArg Subtype.val hh)
        cases he
        rfl⟩⟩
  invFun f :=
    ⟨⟨fun s=>match s with
      | .inl r => if r then f.1.1.1 else f.1.1.2
      | .inr t => (f.2 t).1,
      by
        intro a b h
        cases a with
        | inl aa =>
          cases b with
          | inl bb =>
            cases aa <;> cases bb <;> simp_all
            · exact False.elim (f.1.2 h.symm)
            · exact False.elim (f.1.2 h)
          | inr bb =>
            cases aa <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
            · have hh := (f.2 bb).2.2
              rw [←h,hLoop] at hh
              contradiction
            · have hh := (f.2 bb).2.1
              rw [←h,hLoop] at hh
              contradiction
        | inr aa =>
          cases b with
          | inl bb =>
            cases bb <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
            · have hh := (f.2 aa).2.2
              rw [h,hLoop] at hh
              contradiction
            · have hh := (f.2 aa).2.1
              rw [h,hLoop] at hh
              contradiction
          | inr bb =>
            exact congrArg Sum.inr (f.2.injective (Subtype.ext h))⟩,
      fun r t=>by cases r; exact (f.2 t).2.2; exact (f.2 t).2.1⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    cases i with
    | inl b => cases b <;> rfl
    | inr t => rfl
  right_inv f := by
    cases f with
    | mk p e =>
      cases p with
      | mk p hp =>
        cases p
        rfl

theorem staticLabelledBook_card_ordered (A : V→V→Bool) (hLoop : ∀ x,A x x=false) (j : ℕ) :
    Fintype.card (staticLabelledBook A j)=j.factorial*
      (∑ p : StaticOrderedRoot V, (Fintype.card (staticRootNeighborType A p)).choose j) := by
  classical
  rw [Fintype.card_congr (staticLabelledBook_equiv A hLoop j),Fintype.card_sigma,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]


abbrev StaticUnorderedRoot (V : Type*) := {e : Sym2 V // ¬e.IsDiag}

omit [Fintype V] [DecidableEq V] in
theorem physicalEndpoints_distinct_of_offDiagonal (e : StaticUnorderedRoot V) :
    physicalU e.1≠physicalV e.1 := by
  intro h
  exact e.2 ((physicalEndpoints_spec e.1) ▸ Sym2.mk_isDiag_iff.mpr h)

noncomputable def orientStaticRoot (x : StaticUnorderedRoot V×Bool) : StaticOrderedRoot V :=
  ⟨if x.2 then (physicalU x.1.1,physicalV x.1.1) else (physicalV x.1.1,physicalU x.1.1),by
    cases h : x.2 <;> simp [physicalEndpoints_distinct_of_offDiagonal x.1,
      (physicalEndpoints_distinct_of_offDiagonal x.1).symm]⟩

omit [Fintype V] [DecidableEq V] in
theorem orientStaticRoot_mk (x : StaticUnorderedRoot V×Bool) :
    Sym2.mk.uncurry (orientStaticRoot x).1=x.1.1 := by
  cases h : x.2
  · change Sym2.mk.uncurry (if x.2 then _ else _)=x.1.1
    simp only [h,Bool.false_eq_true,ite_false]
    exact Sym2.eq_swap.trans (physicalEndpoints_spec _)
  · change Sym2.mk.uncurry (if x.2 then _ else _)=x.1.1
    simp only [h,ite_true]
    exact physicalEndpoints_spec _

omit [Fintype V] [DecidableEq V] in
theorem orientStaticRoot_bijective : Function.Bijective (orientStaticRoot (V:=V)) := by
  classical
  constructor
  · intro x y h
    have h1 : x.1=y.1 := Subtype.ext ((orientStaticRoot_mk x).symm.trans
      ((congrArg (fun p : StaticOrderedRoot V=>Sym2.mk.uncurry p.1) h).trans (orientStaticRoot_mk y)))
    rcases x with ⟨u,c⟩
    rcases y with ⟨v,b⟩
    change u=v at h1
    subst v
    cases c <;> cases b
    · rfl
    · exfalso
      exact (physicalEndpoints_distinct_of_offDiagonal u).symm (congrArg (fun p : StaticOrderedRoot V=>p.1.1) h)
    · exfalso
      exact physicalEndpoints_distinct_of_offDiagonal u (congrArg (fun p : StaticOrderedRoot V=>p.1.1) h)
    · rfl
  · intro p
    let e : StaticUnorderedRoot V := ⟨Sym2.mk.uncurry p.1,fun h=>p.2 (Sym2.mk_isDiag_iff.mp h)⟩
    have he := physicalEndpoints_spec e.1
    change Sym2.mk (physicalU e.1) (physicalV e.1)=Sym2.mk p.1.1 p.1.2 at he
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · refine ⟨(e,true),Subtype.ext ?_⟩
      change (physicalU e.1,physicalV e.1)=p.1
      exact Prod.ext h1 h2
    · refine ⟨(e,false),Subtype.ext ?_⟩
      change (physicalV e.1,physicalU e.1)=p.1
      exact Prod.ext h2 h1

omit [DecidableEq V] in
theorem orientedRoot_neighbor_card (A : V→V→Bool) (x : StaticUnorderedRoot V×Bool) :
    Fintype.card (staticRootNeighborType A (orientStaticRoot x))=staticSiteCodegree A x.1.1 := by
  classical
  cases h : x.2
  · let e : staticRootNeighborType A (orientStaticRoot x) ≃
        {t // t∈Finset.univ.filter (fun z=>A (physicalU x.1.1) z=true ∧ A (physicalV x.1.1) z=true)} := {
      toFun := fun z=>⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have hp := z.2
        simpa [orientStaticRoot,h,and_comm] using hp⟩⟩
      invFun := fun z=>⟨z.1,by
        have hp := (Finset.mem_filter.mp z.2).2
        simpa [staticRootNeighborType,orientStaticRoot,h,and_comm] using hp⟩
      left_inv := fun z=>Subtype.ext rfl
      right_inv := fun z=>Subtype.ext rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    rfl
  · let e : staticRootNeighborType A (orientStaticRoot x) ≃
        {t // t∈Finset.univ.filter (fun z=>A (physicalU x.1.1) z=true ∧ A (physicalV x.1.1) z=true)} := {
      toFun := fun z=>⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have hp := z.2
        simpa [orientStaticRoot,h] using hp⟩⟩
      invFun := fun z=>⟨z.1,by
        have hp := (Finset.mem_filter.mp z.2).2
        simpa [staticRootNeighborType,orientStaticRoot,h] using hp⟩
      left_inv := fun z=>Subtype.ext rfl
      right_inv := fun z=>Subtype.ext rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    rfl

theorem staticLabelledBook_card_eq_twice_choose (A : V→V→Bool) (hLoop : ∀ x,A x x=false) (j : ℕ) :
    (Fintype.card (staticLabelledBook A j):ℝ)=2*(j.factorial:ℝ)*staticBookSum A j := by
  classical
  let rootFin : Fintype (StaticUnorderedRoot V) := Subtype.fintype _
  let e : StaticUnorderedRoot V×Bool ≃ StaticOrderedRoot V :=
    Equiv.ofBijective orientStaticRoot orientStaticRoot_bijective
  rw [staticLabelledBook_card_ordered A hLoop j,Nat.cast_mul,Nat.cast_sum]
  have h (m : StaticUnorderedRoot V×Bool) :
      ((Fintype.card (staticRootNeighborType A (e m))).choose j:ℝ)=((staticSiteCodegree A m.1.1).choose j:ℝ) := by
    rw [show e m=orientStaticRoot m by rfl,orientedRoot_neighbor_card]
  rw [←e.sum_comp (fun p=>((Fintype.card (staticRootNeighborType A p)).choose j:ℝ))]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  have hh := Finset.sum_subtype (F:=rootFin) (p:=fun e : Sym2 V=>¬e.IsDiag) (allOffDiagonal : Finset (Sym2 V))
    (fun z=>by simp [allOffDiagonal]) (fun z=>((staticSiteCodegree A z).choose j:ℝ))
  unfold staticBookSum
  rw [hh]
  ring


theorem static_book_common_zero_from_labelled (A : V→V→Bool) (hLoop : ∀ x,A x x=false)
    (hN : 1000≤Fintype.card V)
    (hCount : ∀ j∈({1,2,3}:Finset ℕ),
      |(Fintype.card (staticLabelledBook A j):ℝ)/(Fintype.card V:ℝ)^2-(1/2:ℝ)^j|≤1/2000) :
    (3003/10000:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites A).card := by
  let n := (Fintype.card V:ℝ)
  have hn : 1000≤n := by change (1000:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast hN
  have hsq : 0<n^2 := by positivity
  have h1 := (abs_le.mp (hCount 1 (by simp))).2
  have h2 := (abs_le.mp (hCount 2 (by simp))).1
  have h3 := (abs_le.mp (hCount 3 (by simp))).2
  rw [staticLabelledBook_card_eq_twice_choose A hLoop] at h1 h2 h3
  norm_num [Nat.factorial_succ] at h1 h2 h3
  have hFor₁ : staticBookSum A 1≤(2505/10000:ℝ)*n^2 := by
    have h : 2*staticBookSum A 1/n^2≤(1/2:ℝ)+1/2000 := by
      change 2*staticBookSum A 1/(Fintype.card V:ℝ)^2≤_
      linarith only [h1]
    have hh := (div_le_iff₀ hsq).mp h
    linarith only [hh,sq_nonneg n]
  have hFor₂ : (623/10000:ℝ)*n^2≤staticBookSum A 2 := by
    have h : (1/4:ℝ)-1/2000≤4*staticBookSum A 2/n^2 := by
      change _≤4*staticBookSum A 2/(Fintype.card V:ℝ)^2
      linarith only [h2]
    have hh := (le_div_iff₀ hsq).mp h
    linarith only [hh,sq_nonneg n]
  have hFor₃ : staticBookSum A 3≤(105/10000:ℝ)*n^2 := by
    have h : 12*staticBookSum A 3/n^2≤(1/8:ℝ)+1/2000 := by
      change 12*staticBookSum A 3/(Fintype.card V:ℝ)^2≤_
      linarith only [h3]
    have hh := (div_le_iff₀ hsq).mp h
    linarith only [hh,sq_nonneg n]
  let N := Fintype.card V
  have hL := Nat.pow_le_choose (α:=ℝ) 2 N
  have hp : N+1-2=N-1 := by change 1000≤N at hN; omega
  have hN' : 1≤N := by change 1000≤N at hN; omega
  rw [hp,Nat.cast_sub hN',Nat.cast_one] at hL
  norm_num [Nat.factorial_succ] at hL
  change (n-1)^2/2≤(N.choose 2:ℝ) at hL
  have hNlo : (499/1000:ℝ)*n^2≤(N.choose 2:ℝ) := by
    have hh := mul_nonneg (show 0≤n by linarith) (show 0≤n-1000 by linarith)
    nlinarith only [hL,hh]
  have h := staticFreeSites_third_Bonferroni A
  rw [static_allOffDiagonal_card_choose] at h
  change (3003/10000:ℝ)*n^2≤_
  change (N.choose 2:ℝ)-staticBookSum A 1+staticBookSum A 2-staticBookSum A 3≤_ at h
  linarith only [hNlo,h,hFor₁,hFor₂,hFor₃]


noncomputable def staticLabelledBookNorm {k : ℕ} (G : StaticParityGraphType V k) (j : ℕ) : ℝ :=
  (Fintype.card (staticLabelledBook G.1 j):ℝ)/(Fintype.card (V⊕Bool):ℝ)^2

noncomputable def staticBookVarianceBudget {k : ℕ}
    (P : StaticParityGraphType V k→ℝ) (j : ℕ) : ℝ :=
  ∑ G,P G*(staticLabelledBookNorm G j-(1/2:ℝ)^j)^2

theorem static_global_free_failure_by_book_variance {k : ℕ}
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hN : 1000≤Fintype.card V) :
    weightedTest P (fun G=>decide ((freeFullSites G.1).card<
      (3003/10000:ℝ)*(Fintype.card V:ℝ)^2))≤
      (2000:ℝ)^2*∑ j∈({1,2,3}:Finset ℕ),staticBookVarianceBudget P j := by
  classical
  let bad (j : ℕ) (G : StaticParityGraphType V k) :=
    decide ((1/2000:ℝ)< |staticLabelledBookNorm G j-(1/2:ℝ)^j|)
  have hCover (G : StaticParityGraphType V k)
      (hBad : decide ((freeFullSites G.1).card<(3003/10000:ℝ)*(Fintype.card V:ℝ)^2)=true) :
      (@decide (∃ j∈({1,2,3}:Finset ℕ),bad j G=true) Finset.decidableExistsAndFinset)=true := by
    refine @decide_eq_true _ _ ?_
    by_contra! h
    have hn' : 1000≤Fintype.card (V⊕Bool) := by simp [Fintype.card_sum]; omega
    have hB := static_book_common_zero_from_labelled G.1 G.2.2.1 hn'
      (fun j hj=>le_of_not_gt (fun hj'=>h j hj (decide_eq_true hj')))
    have hcmp : (Fintype.card V:ℝ)≤(Fintype.card (V⊕Bool):ℝ) := by
      rw [Fintype.card_sum,Fintype.card_bool,Nat.cast_add]
      simp
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) hcmp 2
    exact (not_le_of_gt (of_decide_eq_true hBad)) ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans hB)
  have hU := weightedTest_union_bound P hP ({1,2,3}:Finset ℕ) bad
  refine (weightedTest_mono P hP _ _ hCover).trans (hU.trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold weightedTest staticBookVarianceBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G _
  by_cases h : (1/2000:ℝ)< |staticLabelledBookNorm G j-(1/2:ℝ)^j|
  · have habs : (1/2000:ℝ)^2≤|staticLabelledBookNorm G j-(1/2:ℝ)^j|^2 :=
      pow_le_pow_left₀ (by norm_num) h.le _
    rw [sq_abs] at habs
    simp only [bad,h,decide_true,ite_true]
    have hbig : (1:ℝ)≤(2000:ℝ)^2*(staticLabelledBookNorm G j-(1/2:ℝ)^j)^2 := by
      linarith only [habs]
    calc
      _ = P G*1 := (mul_one _).symm
      _ ≤ P G*((2000:ℝ)^2*(staticLabelledBookNorm G j-(1/2:ℝ)^j)^2) :=
        mul_le_mul_of_nonneg_left hbig (hP G)
      _ = _ := by ring
  · simp only [bad,h,decide_false,Bool.false_eq_true,ite_false]
    exact mul_nonneg (by norm_num) (mul_nonneg (hP G) (sq_nonneg _))

end JSP960.BookPrivateCavity.SameM
