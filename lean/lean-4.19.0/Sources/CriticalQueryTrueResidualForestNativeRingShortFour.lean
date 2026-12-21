module

public import CriticalQueryTrueResidualForestNativeRingRetainedLong
public import CriticalQueryTrueResidualSimplePathsSeedRoster
public import Mathlib.Data.Matrix.Notation
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestFinFourEquiv : (Fin 4→V) ≃ V×V×V×V where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

omit [Fintype V] [DecidableEq V] in
theorem forest_four_tape_weight (A : V→V→ℝ) (a b c d : V) :
    forestCyclicTapeWeight A ![a,b,c,d]=A a b*A b c*A c d*A d a := by
  unfold forestCyclicTapeWeight
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero,mul_one]
  change A a b*(A b c*(A c d*A d a))=_
  ring

omit [Fintype V] [DecidableEq V] in
theorem forest_four_tape_injective (a b c d : V) :
    Function.Injective (![a,b,c,d] : Fin 4→V) ↔
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 0 = (![a,b,c,d] : Fin 4→V) 1 from e); exact (by decide : (0:Fin 4) ≠ 1) this
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 0 = (![a,b,c,d] : Fin 4→V) 2 from e); exact (by decide : (0:Fin 4) ≠ 2) this
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 0 = (![a,b,c,d] : Fin 4→V) 3 from e); exact (by decide : (0:Fin 4) ≠ 3) this
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 1 = (![a,b,c,d] : Fin 4→V) 2 from e); exact (by decide : (1:Fin 4) ≠ 2) this
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 1 = (![a,b,c,d] : Fin 4→V) 3 from e); exact (by decide : (1:Fin 4) ≠ 3) this
    · exact fun e=>by have := h (show (![a,b,c,d] : Fin 4→V) 2 = (![a,b,c,d] : Fin 4→V) 3 from e); exact (by decide : (2:Fin 4) ≠ 3) this
  · rintro ⟨h01,h02,h03,h12,h13,h23⟩ i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (h01 e) | exact False.elim (h01 e.symm)
      | exact False.elim (h02 e) | exact False.elim (h02 e.symm)
      | exact False.elim (h03 e) | exact False.elim (h03 e.symm)
      | exact False.elim (h12 e) | exact False.elim (h12 e.symm)
      | exact False.elim (h13 e) | exact False.elim (h13 e.symm)
      | exact False.elim (h23 e) | exact False.elim (h23 e.symm)

def forestFinFourEndsEquiv : (Fin 4→V) ≃ V×V×V×V where
  toFun f := (f 0,f 3,f 2,f 1)
  invFun x := ![x.1,x.2.2.2,x.2.2.1,x.2.1]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

theorem forest_native_C4_as_three_paths (G : SimpleGraph V) [DecidableRel G.Adj] :
    forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G)=
      ∑ a,∑ d∈neighbors G a,residualSimpleThreePaths G a d := by
  let W (a d c b : V) : ℝ := if Function.Injective (![a,b,c,d] : Fin 4→V) then
    forestCyclicTapeWeight (forestAdjMatrix G) ![a,b,c,d] else 0
  unfold forestInjectiveCycleWeight
  calc
    _ = ∑ p : V×V×V×V,W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      refine Fintype.sum_equiv forestFinFourEndsEquiv _ _ ?_
      intro f
      have hf : (![f 0,f 1,f 2,f 3] : Fin 4→V)=f :=
        (forestFinFourEndsEquiv (V:=V)).left_inv f
      change _=(if Function.Injective (![f 0,f 1,f 2,f 3] : Fin 4→V) then
        forestCyclicTapeWeight (forestAdjMatrix G) ![f 0,f 1,f 2,f 3] else 0)
      rw [hf]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a ha
      rw [show neighbors G a=univ.filter (G.Adj a) from rfl,sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases had : G.Adj a d
      · have hda := G.symm had
        have hne : a≠d := G.ne_of_adj had
        rw [if_pos had]
        unfold residualSimpleThreePaths
        rw [if_neg hne]
        rw [show (neighbors G d).erase a=univ.filter (fun c=>c≠a ∧ G.Adj d c) by
          ext c; simp [neighbors,hostHits],sum_filter]
        apply sum_congr rfl
        intro c hc
        rw [show ((#((hostHits G c (neighbors G a)).erase d)):ℝ)=
          ∑ b,if b∈(hostHits G c (neighbors G a)).erase d then (1:ℝ) else 0 by
            rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]]
        rw [ite_sum_zero]
        apply sum_congr rfl
        intro b hb
        unfold W
        simp only [forest_four_tape_injective,forest_four_tape_weight]
        simp only [neighbors,hostHits,mem_erase,mem_filter,mem_univ,true_and]
        by_cases hab : G.Adj a b <;> by_cases hbc : G.Adj b c <;> by_cases hcd : G.Adj c d
        all_goals
          have hcb : G.Adj c b↔G.Adj b c := G.adj_comm c b
          have hdc : G.Adj d c↔G.Adj c d := G.adj_comm d c
          simp only [hcb,hdc,forestAdjMatrix,hab,hbc,hcd,hda,if_true,if_false]
          try simp [hab,hbc,hcd]
          try have h01 := G.ne_of_adj hab
          try have h12 := G.ne_of_adj hbc
          try have h23 := G.ne_of_adj hcd
        all_goals
          by_cases hac : a=c <;> by_cases hbd : b=d <;>
            simp [hac,hbd,h01,h12,h23,hne,eq_comm (a:=c) (b:=a)]
      · have hm : d∉neighbors G a := by simpa [neighbors,hostHits] using had
        have hda : ¬G.Adj d a := fun h=>had (G.symm h)
        rw [if_neg had]
        apply sum_eq_zero
        intro c hc
        apply sum_eq_zero
        intro b hb
        unfold W
        rw [forest_four_tape_weight]
        simp [forestAdjMatrix,hda]

#print axioms forest_native_C4_as_three_paths
#print axioms forest_four_tape_weight
#print axioms forest_four_tape_injective
end
end JSP960.CriticalQuery.FixedSample
