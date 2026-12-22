module

public import CriticalQueryTrueResidualForestNativeJansonActual
public import CriticalQueryTrueResidualForestNativeWeightedCycle
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_cycle_embedding_at_root (G : SimpleGraph V) {D : Finset V}
    (hD : forestCycleSupport G D) (x : V) (hx : x∈D) (m : ℕ) (hM : D.card=m+1) :
    ∃ f : Fin (m+1)→V,Function.Injective f ∧
      (∀ i,G.Adj (f i) (f (i+1))) ∧ univ.image f=D ∧ f 0=x := by
  obtain ⟨k,hk,e,he,hA,hE⟩ := hD
  have hLen : k+1=m+1 := by
    rw [←hM,←hE,card_image_of_injective _ he,card_univ,Fintype.card_fin]
  have hEq : k=m := by omega
  subst k
  rw [←hE] at hx
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hx
  let f : Fin (m+1)→V := fun i=>e (i+j)
  refine ⟨f,fun a b h=>add_right_cancel (he h),?_,?_,?_⟩
  · intro i
    simpa only [f,show i+1+j=i+j+1 by abel] using hA (i+j)
  · rw [←hE]
    ext y
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i+j,hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i-j,by simpa only [f,sub_add_cancel] using hi⟩
  · simp [f,hj']

theorem forest_root_cycle_support_mass (G : SimpleGraph V) (S : Finset (Finset V))
    (hG : ∀ D∈S,forestCycleSupport G D) (x : V) (m : ℕ) :
    (((S.filter (fun D=>D.card=m+1 ∧ x∈D)).card:ℝ))≤
      forestCyclicRootMass (n:=m+1) (forestAdjMatrix G) x := by
  let F := S.filter (fun D=>D.card=m+1 ∧ x∈D)
  have hs (D : Finset V) (hD : D∈F) : ∃ f : Fin (m+1)→V,Function.Injective f ∧
      (∀ i,G.Adj (f i) (f (i+1))) ∧ univ.image f=D ∧ f 0=x := by
    obtain ⟨hS,hm,hx⟩ := mem_filter.mp hD
    exact forest_cycle_embedding_at_root G (hG D hS) x hx m hm
  let f : (D : Finset V)→(hD : D∈F)→(Fin (m+1)→V) := fun D hD=>(hs D hD).choose
  let W := fun z : Fin (m+1)→V=>z 0=x ∧ ∀ i,G.Adj (z i) (z (i+1))
  have hBound : F.card≤(univ.filter W).card := by
    apply card_le_card_of_injOn (s:=F) (t:=univ.filter W) (fun D=>if h : D∈F then f D h else fun _=>x)
    · intro D hD
      change D∈F at hD
      dsimp only
      rw [dite_eq_left hD]
      exact mem_filter.mpr ⟨mem_univ _,(hs D hD).choose_spec.2.2.2,(hs D hD).choose_spec.2.1⟩
    · intro D hD C hC he
      change D∈F at hD
      change C∈F at hC
      dsimp only at he
      rw [dite_eq_left hD,dite_eq_left hC] at he
      have hEq : f D hD=f C hC := he
      exact (hs D hD).choose_spec.2.2.1.symm.trans ((congrArg (fun z=>univ.image z) hEq).trans
        (hs C hC).choose_spec.2.2.1)
  refine (Nat.cast_le.mpr hBound).trans ?_
  rw [card_filter,Nat.cast_sum]
  unfold forestCyclicRootMass
  apply sum_le_sum
  intro z hz
  by_cases hw : W z
  · rw [ite_eq_left hw,ite_eq_left hw.1]
    unfold forestCyclicTapeWeight forestAdjMatrix
    simp only [hw.2,ite_true,prod_const_one,Nat.cast_one]
    simp
  · rw [ite_eq_right hw,Nat.cast_zero]
    split
    · exact prod_nonneg (fun i _=>by unfold forestAdjMatrix; split <;> positivity)
    · exact le_rfl

#print axioms forest_root_cycle_support_mass
end
end JSP960.CriticalQuery.FixedSample
