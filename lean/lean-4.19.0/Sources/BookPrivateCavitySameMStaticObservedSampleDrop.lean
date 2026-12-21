module

public import BookPrivateCavitySameMStaticObservedComponentGate
public import BookPrivateCavitySameMStaticDroppedFourSpokes
public import BookPrivateCavitySameMStaticActualSampleVariance
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable def spokeBlockCodegree (row : I→Bool→V→Bool) (i : I) (a : Bool)
    (j : I) (b : Bool) : ℝ :=
  ∑ x,spokeBit row i a x*spokeBit row j b x

omit [DecidableEq V] in
theorem fourSpokeDroppedBudget_factor (row : I→Bool→V→Bool) (i : I) :
    fourSpokeDroppedBudget row i =
      ∑ j : I, if j=i then 0 else ∑ b : Bool,(∑ a : Bool,spokeBlockCodegree row i a j b)^2 := by
  classical
  unfold fourSpokeDroppedBudget
  simp_rw [Finset.mul_sum]
  have hmove :
    (∑ x,∑ y,∑ j, (∑ a : Bool,∑ e : Bool,spokeBit row i a x*spokeBit row i e y)*
      (if j=i then 0 else ∑ b : Bool,spokeBit row j b x*spokeBit row j b y)) =
    (∑ j,∑ x,∑ y, (∑ a : Bool,∑ e : Bool,spokeBit row i a x*spokeBit row i e y)*
      (if j=i then 0 else ∑ b : Bool,spokeBit row j b x*spokeBit row j b y)) := by
    conv_lhs =>
      enter [2,x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hmove]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · simp [h]
  · simp only [if_neg h]
    let L (x : V) (b : Bool) := ∑ a : Bool,spokeBit row i a x*spokeBit row j b x
    have he (x y : V) :
        (∑ a : Bool,∑ e : Bool,spokeBit row i a x*spokeBit row i e y)*
          (∑ b : Bool,spokeBit row j b x*spokeBit row j b y) =
          ∑ b : Bool,L x b*L y b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold L
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro e _
      ring
    simp_rw [he]
    conv_lhs =>
      enter [2,x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←pow_two]
    congr 1
    unfold L spokeBlockCodegree
    exact Finset.sum_comm


omit [DecidableEq V] in
theorem dropped_four_spokes_from_codegree (row : I→Bool→V→Bool) (i : I) (D : ℝ)
    (hC : ∀ j,j≠i→∀ a b,spokeBlockCodegree row i a j b≤D) :
    fourSpokeDroppedBudget row i≤8*(Fintype.card I:ℝ)*D^2 := by
  rw [fourSpokeDroppedBudget_factor]
  calc
    _ ≤ ∑ _j : I,8*D^2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j=i
      · rw [if_pos h]; positivity
      · simp only [if_neg h]
        calc
          _ ≤ ∑ _b : Bool,(2*D)^2 := by
            apply Finset.sum_le_sum
            intro b _
            apply pow_le_pow_left₀ (Finset.sum_nonneg fun a _=>by unfold spokeBlockCodegree spokeBit; positivity) _ _
            calc
              _ ≤ ∑ _a : Bool,D := Finset.sum_le_sum fun a _=>hC j h a b
              _ = _ := by simp [nsmul_eq_mul]
          _ = _ := by simp [nsmul_eq_mul]; ring
    _ = _ := by simp [nsmul_eq_mul]; ring

noncomputable local instance (w : (I×Bool)↪V) : Fintype (rootOutside w) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

local instance (w : (I×Bool)↪V) : DecidableEq (rootOutside w) := by
  unfold rootOutside; infer_instance

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem block_spoke_codegree_le_full (A : V→V→Bool) (w : (I×Bool)↪V)
    (i : I) (a : Bool) (j : I) (b : Bool) :
    spokeBlockCodegree (blockRow A w) i a j b≤
      ∑ z : V, (if A (w (i,a)) z then (1:ℝ) else 0)*(if A (w (j,b)) z then 1 else 0) := by
  classical
  unfold spokeBlockCodegree spokeBit blockRow
  let f := fun z : V=>(if A (w (i,a)) z then (1:ℝ) else 0)*(if A (w (j,b)) z then 1 else 0)
  change (∑ z : rootOutside w,f z.1)≤∑ z,f z
  let e : rootOutside w ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (Finset.univ.map e))
    (fun z _ _=>by unfold f; positivity)
  rwa [Finset.sum_map] at h

theorem physical_dropped_crossPayoff_from_codegree (A : V→V→Bool) (w : (I×Bool)↪V)
    (i : I) {J : Type*} [DecidableEq J] (comp : rootOutside w→J) (m D : ℝ)
    (hC : ∀ u v,u≠v→ (∑ z,(if A u z then (1:ℝ) else 0)*(if A v z then 1 else 0))≤D) :
    |rowCrossPayoff comp (fullSamplePairWeight (blockExterior A w) (blockRow A w) i m) (blockRow A w i) -
      rowCrossPayoff comp (reducedSamplePairWeight (blockExterior A w) m) (blockRow A w i)| ≤
      8*(Fintype.card I:ℝ)*D^2 := by
  refine (root_drop_crossPayoff_error _ _ i comp m).trans ((dropped_error_le_four_positive_spokes _ i).trans ?_)
  apply dropped_four_spokes_from_codegree
  intro j hj a b
  refine (block_spoke_codegree_le_full A w i a j b).trans (hC _ _ ?_)
  intro h
  exact hj (congrArg Prod.fst (w.injective h)).symm

def rootBoolPair (x y : V) (h : x≠y) : Bool↪V :=
  ⟨fun b=>if b then y else x,by
    intro a b he
    cases a <;> cases b <;> simp_all⟩

omit [Fintype I] [DecidableEq I] in
theorem arbitrary_permuted_pair_edge_bound (A : V→V→Bool) (x y : V) (hxy : x≠y)
    (hN : 2≤Fintype.card V) (D : ℝ) (hD : ∀ u,degreeReal A u≤D) :
    weightedTest (rootSampleMass V) (fun e=>A (e x) (e y))≤D/((Fintype.card V:ℝ)-1) := by
  classical
  let N := (Fintype.card V:ℝ)
  have hN' : (2:ℝ)≤N := by change (2:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast hN
  let f (p : Bool↪V) : ℝ := if A (p false) (p true) then 1 else 0
  have hp := uniform_perm_embedding_marginal (rootBoolPair x y hxy) f
  have hEq : weightedTest (rootSampleMass V) (fun e=>A (e x) (e y)) =
      (∑ e : Equiv.Perm V,f (permImageEmbedding e (rootBoolPair x y hxy)))/(Fintype.card (Equiv.Perm V):ℝ) := by
    unfold weightedTest rootSampleMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    simp only [f,permImageEmbedding,rootBoolPair,Function.Embedding.coeFn_mk,Bool.false_eq_true,
      if_false,ite_true]
    by_cases hh : A (e x) (e y)=true <;> simp [hh]
  rw [hEq,hp]
  have hC : (Fintype.card (Bool↪V):ℝ)=N*(N-1) := by
    rw [Fintype.card_embedding_eq,Fintype.card_bool,Nat.descFactorial_succ,
      Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.sub_zero,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤Fintype.card V),Nat.cast_one]
    exact mul_comm _ _
  rw [hC]
  let g (z : V×V) : ℝ := if A z.1 z.2 then 1 else 0
  let φ (p : Bool↪V) : V×V := (p false,p true)
  have hi : Function.Injective φ := by
    intro a b h
    ext c
    cases c
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hBound : (∑ p : Bool↪V,f p)≤N*D := by
    calc
      _ = ∑ q∈(Finset.univ : Finset (Bool↪V)).image φ,g q := by
        rw [Finset.sum_image (fun _ _ _ _ h=>hi h)]
      _ ≤ ∑ q : V×V,g q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by unfold g; positivity)
      _ = ∑ u,degreeReal A u := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro u _
        unfold g degreeReal fullNeighbors
        rw [show (((Finset.univ.filter (fun y=>A u y)).card:ℕ):ℝ)=
          ∑ _v∈Finset.univ.filter (fun y=>A u y),(1:ℝ) by simp,Finset.sum_filter]
      _ ≤ ∑ _u : V,D := Finset.sum_le_sum fun u _=>hD u
      _ = _ := by simp [N,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hBound (mul_nonneg (by linarith) (by linarith))).trans_eq ?_
  have hN0 : N≠0 := by linarith
  have hN1 : N-1≠0 := by linarith
  change _ = D/(N-1)
  field_simp
  ring

theorem sampled_root_internal_edge_bound (A : V→V→Bool) (w : (I×Bool)↪V)
    (hL : ∀ x,A x x=false) (hN : 2≤Fintype.card V) (D : ℝ) (hD0 : 0≤D)
    (hD : ∀ u,degreeReal A u≤D) :
    weightedTest (rootSampleMass V) (fun e=>decide (∃ a b : I×Bool,A (e (w a)) (e (w b))=true))≤
      (Fintype.card (I×Bool):ℝ)^2*(D/((Fintype.card V:ℝ)-1)) := by
  classical
  let f (p : (I×Bool)×(I×Bool)) (e : Equiv.Perm V) := A (e (w p.1)) (e (w p.2))
  let C := D/((Fintype.card V:ℝ)-1)
  have hn : (2:ℝ)≤Fintype.card V := by exact_mod_cast hN
  have hC : 0≤C := div_nonneg hD0 (by linarith)
  refine (weightedTest_mono _ (fun _=>by unfold rootSampleMass; positivity) _
    (fun e=>decide (∃ p∈(Finset.univ : Finset ((I×Bool)×(I×Bool))),f p e=true)) ?_).trans ?_
  · intro e he
    obtain ⟨a,b,h⟩ := of_decide_eq_true he
    exact decide_eq_true ⟨(a,b),Finset.mem_univ _,h⟩
  refine (weightedTest_union_bound _ (fun _=>by unfold rootSampleMass; positivity) _ f).trans ?_
  calc
    _ ≤ ∑ _p : (I×Bool)×(I×Bool),C := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.1=p.2
      · simpa [f,hp,hL,weightedTest] using hC
      · exact arbitrary_permuted_pair_edge_bound A _ _ (fun he=>hp (w.injective he)) hN D hD
    _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,C,pow_two,Nat.cast_mul]

end JSP960.BookPrivateCavity.SameM
