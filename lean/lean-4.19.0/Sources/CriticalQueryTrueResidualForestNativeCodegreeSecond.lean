module

public import CriticalQueryTrueResidualForestNativeCorePlantedFIFO
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_c4_codegree_factorial (G : SimpleGraph V) [DecidableRel G.Adj] :
    forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G) =
      ∑ a,∑ c,codegreeOff G a c*(codegreeOff G a c-1) := by
  let W (a c b d : V) : ℝ := if Function.Injective (![a,b,c,d] : Fin 4→V) then
    forestCyclicTapeWeight (forestAdjMatrix G) ![a,b,c,d] else 0
  let e : (Fin 4→V) ≃ V×V×V×V :=
    ⟨fun f=>(f 0,f 2,f 1,f 3),fun p=>![p.1,p.2.2.1,p.2.1,p.2.2.2],
      by intro f; funext i; fin_cases i <;> rfl,
      by rintro ⟨a,c,b,d⟩; rfl⟩
  unfold forestInjectiveCycleWeight
  calc
    _ = ∑ p : V×V×V×V,W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      apply Fintype.sum_equiv e
      intro f
      have hf := e.left_inv f
      change (![f 0,f 1,f 2,f 3] : Fin 4→V)=f at hf
      change _=(if Function.Injective (![f 0,f 1,f 2,f 3] : Fin 4→V) then
        forestCyclicTapeWeight (forestAdjMatrix G) ![f 0,f 1,f 2,f 3] else 0)
      rw [hf]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      by_cases hac : a=c
      · subst c
        simp only [codegreeOff,if_true]
        apply (sum_eq_zero fun b _=>sum_eq_zero fun d _=>by
          simp [W,forest_four_tape_injective]).trans
        simp
      let H := hostHits G c (neighbors G a)
      have hCode : codegreeOff G a c=(H.card:ℝ) := by
        have hs : hostHits G a (neighbors G c)=H := by
          ext v
          simp [H,hostHits,neighbors,and_comm]
        simp [codegreeOff,hac,hs]
      rw [hCode]
      have hW (b d : V) : W a c b d=(if b∈H ∧ d∈H ∧ b≠d then 1 else 0) := by
        simp only [W,forest_four_tape_weight,forest_four_tape_injective,H,hostHits,neighbors,
          mem_filter,mem_univ,true_and,forestAdjMatrix, ← G.adj_comm c b, ←G.adj_comm a d]
        by_cases hab : G.Adj a b <;> by_cases hcb : G.Adj c b <;>
          by_cases hcd : G.Adj c d <;> by_cases had : G.Adj a d
        all_goals
          simp only [hab,hcb,hcd,had,if_true,if_false,mul_zero,zero_mul,one_mul,mul_one,
            true_and,false_and,and_false,hac]
        all_goals
          try simp [hab,hcb,hcd,had]
          try exact Iff.rfl
          try have H₁ := G.ne_of_adj hab
          try have H₂ := (G.ne_of_adj hcb).symm
          try have H₃ := G.ne_of_adj hcd
          try have H₄ := G.ne_of_adj had
          try simp [H₁,H₂,H₃,H₄,hac]
      simp_rw [hW]
      have h (b : V) : (∑ d,if b∈H ∧ d∈H ∧ b≠d then (1:ℝ) else 0) =
          if b∈H then (H.card:ℝ)-1 else 0 := by
        by_cases hb : b∈H
        · simp only [hb,true_and,if_true]
          rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
          have he : (univ.filter fun d=>d∈H ∧ b≠d) = H.erase b := by
            ext d; simp [eq_comm,and_comm]
          rw [he,card_erase_of_mem hb,Nat.cast_sub (card_pos.mpr ⟨b,hb⟩)]
          norm_num
        · simp [hb]
      simp_rw [h]
      rw [←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]

theorem forest_off_codegree_second_exact (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ a,∑ c,(codegreeOff G a c)^2) =
      forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G) +
      ∑ a,degreeReal G a*(degreeReal G a-1) := by
  rw [forest_c4_codegree_factorial,←forest_off_codegree_degree_factorial,
    sum_comm (f:=fun a c=>codegreeOff G c a),←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  ring

theorem forest_off_codegree_second_from_p3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D : ℝ) (hD : 0≤D) (hP : 0≤P)
    (hDegree : ∀ x,degreeReal G x≤D)
    (hPaths : ∀ x y,x≠y → residualSimpleThreePaths G x y≤P) :
    (∑ a,∑ c,(codegreeOff G a c)^2)≤(Fintype.card V:ℝ)*(D*P+D^2) := by
  rw [forest_off_codegree_second_exact,forest_native_C4_as_three_paths]
  have h₁ : (∑ a,∑ d∈neighbors G a,residualSimpleThreePaths G a d)≤
      (Fintype.card V:ℝ)*(D*P) := by
    calc
      _ ≤ ∑ _a : V,D*P := by
        apply sum_le_sum
        intro a _
        calc
          _ ≤ ∑ _d∈neighbors G a,P := sum_le_sum fun d hd=>hPaths a d
            (G.ne_of_adj ((mem_filter.mp hd).2))
          _ = degreeReal G a * P := by simp [degreeReal]
          _ ≤ D*P := mul_le_mul_of_nonneg_right (hDegree a) hP
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]
  have h₂ : (∑ a,degreeReal G a*(degreeReal G a-1))≤(Fintype.card V:ℝ)*D^2 := by
    calc
      _ ≤ ∑ _a : V,D^2 := by
        apply sum_le_sum
        intro a _
        have h : 0≤degreeReal G a := by unfold degreeReal; positivity
        have hh : degreeReal G a*degreeReal G a ≤ D*D :=
          mul_le_mul (hDegree a) (hDegree a) h hD
        nlinarith only [hh,h]
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms forest_off_codegree_second_from_p3
#print axioms forest_off_codegree_second_exact
end
end JSP960.CriticalQuery.FixedSample
