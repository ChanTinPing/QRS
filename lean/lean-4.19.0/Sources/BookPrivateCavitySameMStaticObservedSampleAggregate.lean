module

public import BookPrivateCavitySameMStaticObservedCrossPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {X : Type*} [Fintype X]
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem finite_weighted_cauchy_two (w f : X → ℝ) (hW : ∀ x,0≤w x) :
    (∑ x,w x*|f x|) ≤ Real.sqrt (∑ x,w x)*Real.sqrt (∑ x,w x*(f x)^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X)
      (fun x=>Real.sqrt (w x)) (fun x=>Real.sqrt (w x)*|f x|)
  simp_rw [←mul_assoc,←pow_two,Real.sq_sqrt (hW _)] at h
  simpa only [mul_pow,Real.sq_sqrt (hW _),sq_abs] using h

theorem finite_weighted_sample_split (w f g : X → ℝ) (hW : ∀ x,0≤w x) (ht : ∑ x,w x≤1)
    (bad : X → Bool) (p A B D : ℝ) (hD : 0≤D)
    (hBad : (∑ x,if bad x then w x else 0)≤p)
    (hF : (∑ x,w x*(f x)^2)≤A)
    (hG : (∑ x,if bad x then 0 else w x*(g x)^2)≤B)
    (hDrop : ∀ x,bad x=false→|f x-g x|≤D) :
    (∑ x,w x*|f x|)≤Real.sqrt B+D+Real.sqrt p*Real.sqrt A := by
  let wb (x : X) := if bad x then w x else 0
  let wg (x : X) := if bad x then 0 else w x
  have hb (x : X) : 0≤wb x := by cases h : bad x <;> simp [wb,h,hW]
  have hg (x : X) : 0≤wg x := by cases h : bad x <;> simp [wg,h,hW]
  have hgt : (∑ x,wg x)≤1 := (Finset.sum_le_sum (fun x _=>by
    cases h : bad x <;> simp [wg,h,hW])).trans ht
  have hbt : (∑ x,wb x*(f x)^2)≤A := (Finset.sum_le_sum (fun x _=>by
    cases h : bad x
    · simpa [wb,h] using mul_nonneg (hW x) (sq_nonneg (f x))
    · simp [wb,h])).trans hF
  have hgt' : (∑ x,wg x*(g x)^2)≤B := by
    refine (le_of_eq (Finset.sum_congr rfl (fun x _=>?_))).trans hG
    cases h : bad x <;> simp [wg,h]
  have h1 := (finite_weighted_cauchy_two wg g hg).trans
    (mul_le_mul (Real.sqrt_le_sqrt hgt) (Real.sqrt_le_sqrt hgt')
      (Real.sqrt_nonneg _) (by simp : 0≤Real.sqrt 1))
  have h2 := (finite_weighted_cauchy_two wb f hb).trans
    (mul_le_mul (Real.sqrt_le_sqrt hBad) (Real.sqrt_le_sqrt hbt) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_one,one_mul] at h1
  have h3 : (∑ x,wg x*D)≤D := by
    rw [←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hgt hD).trans_eq (one_mul _)
  have hAll : (∑ x,w x*|f x|)≤(∑ x,wg x*|g x|)+(∑ x,wg x*D)+(∑ x,wb x*|f x|) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    cases h : bad x
    · simp only [wg,wb,h,Bool.false_eq_true,if_false,zero_mul,add_zero,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (hW x)
      have hs : f x=g x+(f x-g x) := by ring
      calc
        _ = |g x+(f x-g x)| := congrArg abs hs
        _ ≤ |g x|+|f x-g x| := abs_add_le ..
        _ ≤ _ := add_le_add_left (hDrop x h) _
    · simp [wg,wb,h]
  exact hAll.trans (add_le_add (add_le_add h1 h3) h2)


theorem rootSampleMass_sum (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ e : Equiv.Perm V,rootSampleMass V e=1 := by
  unfold rootSampleMass
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have h : (0:ℝ)<Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  field_simp

omit [DecidableEq I] in
theorem root_sample_uniform_first (w : (I×Bool)↪V) (y : (Bool↪V) → ℝ)
    (hI : 0<(Fintype.card I:ℝ)) :
    (∑ e,rootSampleMass V e*((∑ i,y (sampledRootPair w e i))/(Fintype.card I:ℝ)))=
      (∑ p,y p)/(Fintype.card (Bool↪V):ℝ) := by
  unfold rootSampleMass
  simp_rw [←mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
  rw [Finset.sum_comm]
  have h (i : I) :
      (∑ e : Equiv.Perm V,1/(Fintype.card (Equiv.Perm V):ℝ)*y (sampledRootPair w e i))=
        (∑ p,y p)/(Fintype.card (Bool↪V):ℝ) := by
    rw [←Finset.mul_sum]
    convert sampledRootPair_single_marginal w i y using 1
    ring
  simp_rw [h]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact mul_div_cancel_left₀ _ hI.ne'

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem root_sample_mean_square_pointwise (w : (I×Bool)↪V) (e : Equiv.Perm V) (y : (Bool↪V) → ℝ)
    (hI : 0<(Fintype.card I:ℝ)) :
    ((∑ i,y (sampledRootPair w e i))/(Fintype.card I:ℝ))^2 ≤
      (∑ i,(y (sampledRootPair w e i))^2)/(Fintype.card I:ℝ) := by
  let n := (Fintype.card I:ℝ)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun i=>y (sampledRootPair w e i)) (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at h
  rw [div_pow]
  have hD : 0<n^2 := sq_pos_of_pos hI
  apply (div_le_iff₀ hD).mpr
  change _≤((∑ i,(y (sampledRootPair w e i))^2)/n)*n^2
  rw [show ∀ x : ℝ,x/n*n^2=x*n by intro x; field_simp [show n≠0 from hI.ne']; ring]
  exact h

omit [DecidableEq I] in
theorem root_sample_uniform_second (w : (I×Bool)↪V) (y : (Bool↪V) → ℝ)
    (hI : 0<(Fintype.card I:ℝ)) :
    (∑ e,rootSampleMass V e*((∑ i,y (sampledRootPair w e i))/(Fintype.card I:ℝ))^2)≤
      (∑ p,(y p)^2)/(Fintype.card (Bool↪V):ℝ) :=
  (Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (root_sample_mean_square_pointwise w e y hI)
    (by unfold rootSampleMass; positivity))).trans_eq (root_sample_uniform_first w (fun p=>(y p)^2) hI)


noncomputable def physicalPairCross {k : ℕ} (G : StaticParityGraphType V k) (u v : V⊕Bool) : ℝ :=
  rootCrossColor G.1 (physicalColorCenter G.1) u v (staticActualComp G u v)

theorem physicalPairCross_diag {k : ℕ} (G : StaticParityGraphType V k) (u : V⊕Bool) :
    physicalPairCross G u u=0 := by
  classical
  have hc : crossTipPairs G.1 u u (staticActualComp G u u)=∅ := by
    ext xy
    simp [crossTipPairs,distinctCycle]
  simp [physicalPairCross,rootCrossColor,hc]

noncomputable def physicalRootCrossMean {k : ℕ} (G : StaticParityGraphType V k) : ℝ :=
  (∑ p : Bool↪(V⊕Bool),physicalPairCross G (p false) (p true))/(Fintype.card (Bool↪(V⊕Bool)):ℝ)

theorem physicalCrossTotal_eq_mean_times {k : ℕ} (G : StaticParityGraphType V k) :
    physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)=
      (Fintype.card (Bool↪(V⊕Bool)):ℝ)*physicalRootCrossMean G := by
  classical
  let J := Bool↪(V⊕Bool)
  let e : J↪((V⊕Bool)×(V⊕Bool)) :=
    ⟨fun p=>(p false,p true),by intro p q h; ext b; cases b; exact congrArg Prod.fst h; exact congrArg Prod.snd h⟩
  let f (p : (V⊕Bool)×(V⊕Bool)) := physicalPairCross G p.1 p.2
  have hMap : (Finset.univ : Finset J).map e=allOrderedRootPairs V := by
    ext p
    simp only [Finset.mem_map,allOrderedRootPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,rfl⟩
      exact fun h=>Bool.false_ne_true (a.injective h)
    · intro h
      exact ⟨rootBoolPair p.1 p.2 h,Prod.ext rfl rfl⟩
  have hSub : (∑ p∈allOrderedRootPairs V,f p)=∑ p,f p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have h : p.1=p.2 := by simpa [allOrderedRootPairs] using hp
    unfold f
    rw [h,physicalPairCross_diag]
  have hN : (Fintype.card J:ℝ)≠0 := by
    have hJ : Nonempty J := ⟨rootBoolPair (Sum.inr false) (Sum.inr true) (by simp)⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card J≠0)
  unfold physicalRootCrossMean
  change _=(Fintype.card J:ℝ)*((∑ p : J,f (e p))/(Fintype.card J:ℝ))
  rw [mul_div_cancel₀ _ hN]
  rw [←Finset.sum_map, hMap,hSub,Fintype.sum_prod_type]
  rfl

end JSP960.BookPrivateCavity.SameM
