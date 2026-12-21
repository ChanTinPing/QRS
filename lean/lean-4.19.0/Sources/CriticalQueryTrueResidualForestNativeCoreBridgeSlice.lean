module

public import CriticalQueryTrueResidualForestNativeCoreBridgeRoot
public import CriticalQueryFixedSampleMoments
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_slice_increasing_event_upper (E : Finset V → Prop)
    (hE : ∀ A B,A⊆B → E A → E B)
    (q t : ℝ) (hq : 0≤q) (hq₁ : q≤1) (ht : 0≤t) (ht₁ : t≤1)
    (k : ℕ) (hk : k≤Fintype.card V) :
    let N := Fintype.card V
    sliceMean (univ:Finset V) k (fun S=>if E S then 1 else 0) ≤
       eventProb (bitField q hq hq₁) (fun w=>E (forestPositiveSites w))+
       Real.exp ((N:ℝ)*q*t^2-t*((N:ℝ)*q-(k:ℝ))) := by
  classical
  let F := fun S=>if E S then (1:ℝ) else 0
  let f := fun S=>1-F S
  have hf (A B : Finset V) (hAB : A⊆B) : f B≤f A := by
    by_cases h : E A
    · simp [f,F,h,hE A B hAB h]
    · by_cases H : E B <;> norm_num [f,F,h,H]
  have hf0 (A : Finset V) : 0≤f A := by unfold f F; split <;> norm_num
  have hf1 (A : Finset V) : f A≤1 := by unfold f F; split <;> norm_num
  have H := (forest_bitfield_exact_slice_sandwich q hq hq₁ f hf hf0 hf1 k hk).1
  have hBin := (forest_binomial_two_one_sided_tails (Fintype.card V) k q t hq hq₁ ht ht₁).2
  have hS : (range (Fintype.card V+1)).filter (fun j=>j<k)⊆(range (Fintype.card V+1)).filter (fun j=>j≤k) := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.le⟩
  have hBin' := (sum_le_sum_of_subset_of_nonneg hS (fun j _ _=>show 0≤forestBinomialMass
      (Fintype.card V) q j by
        unfold forestBinomialMass
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (pow_nonneg (sub_nonneg.mpr hq₁) _))).trans hBin
  have hSlice : sliceMean (univ:Finset V) k f=1-sliceMean (univ:Finset V) k F := by
    unfold f
    rw [sliceMean_sub,sliceMean_const _ _ (by simpa using hk)]
  have hFull : pathMean (bitField q hq hq₁) (fun w=>f (forestPositiveSites w)) =
      1-eventProb (bitField q hq hq₁) (fun w=>E (forestPositiveSites w)) := by
    unfold pathMean eventProb f
    conv_rhs => rw [←(bitField (E:=V) q hq hq₁).total,←sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    by_cases h : E (forestPositiveSites w) <;> simp [F,h]
  dsimp only at H ⊢
  rw [hSlice,hFull] at H
  change sliceMean univ k F≤_
  linarith only [H,hBin']

def forestRetainedCoreBridge (G : SimpleGraph V) (K : Finset ℕ) (L : ℕ) (S : Finset V) : Prop :=
  ∃ j<L,∃ z : ForestBridgeWitness V j,
    forestBridgeTapeOK G (forestCoreCatalogLengths G K) z ∧ forestBridgeTapeSites z⊆S

theorem forest_exact_slice_core_bridge_bound (G : SimpleGraph V) (K : Finset ℕ) (M L k : ℕ)
    (hK : ∀ j∈K,3≤j ∧ j≤M) (hk : k≤Fintype.card V) (hN : 0<Fintype.card V)
    (x q lam nu B : ℝ) (φ : V→ℝ) (hx : 0≤x) (hx₁ : x≤1)
    (hq : 0<q) (hq₁ : q≤1) (hl : 0<lam)
    (hqi : q=(k:ℝ)/(Fintype.card V:ℝ)*(1+x))
    (hν : nu=q*lam) (hν₁ : nu<1) (hB : 0≤B)
    (hφ : ∀ z,1/2≤φ z∧φ z≤2)
    (hev : ∀ z,(∑ y,forestAdjMatrix G z y*φ y)=lam*φ z)
    (hRet : ∀ z j,3≤j → forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom z) j z≤B) :
    sliceMean (univ:Finset V) k (fun S=>if forestRetainedCoreBridge G K L S then 1 else 0) ≤
      4*(Fintype.card V:ℝ)*B^2/(q*(1-nu)^3)+Real.exp (-(k:ℝ)*x^2/8) := by
  classical
  let E := forestRetainedCoreBridge G K L
  have hE (A C : Finset V) (hAC : A⊆C) : E A → E C := by
    rintro ⟨j,hj,z,hZ,hS⟩
    exact ⟨j,hj,z,hZ,hS.trans hAC⟩
  have ht : 0≤x/4 := by linarith only [hx]
  have ht₁ : x/4≤1 := by linarith only [hx₁]
  have H := forest_slice_increasing_event_upper E hE q (x/4) hq.le hq₁ ht ht₁ k hk
  have h := forest_any_core_bridge_from_return G K M L hK q lam nu B φ hq hq₁ hl hν hν₁ hB hφ hev hRet
  have he : (fun w=>E (forestPositiveSites w)) =
      (fun w=>∃ j<L,∃ z : ForestBridgeWitness V j,
        forestBridgeTapeOK G (forestCoreCatalogLengths G K) z ∧ allPresent (forestBridgeTapeSites z) w) := by
    funext w
    apply propext
    unfold E forestRetainedCoreBridge forestPositiveSites allPresent
    simp only [subset_iff,mem_filter,mem_univ,true_and]
  have hm := (forest_core_tuned_deviation _ k hN x hx hx₁).2
  dsimp only at H hm
  rw [←hqi] at hm
  rw [he] at H
  exact H.trans (add_le_add h (Real.exp_le_exp.mpr hm))

#print axioms forest_slice_increasing_event_upper
#print axioms forest_exact_slice_core_bridge_bound
end
end JSP960.CriticalQuery.FixedSample
