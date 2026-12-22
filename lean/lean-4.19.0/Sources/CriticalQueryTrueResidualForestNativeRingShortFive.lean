module

public import CriticalQueryTrueResidualForestNativeRingShortFour
public import CriticalQueryTrueResidualForestNativeRingHost
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestFinFiveEndsEquiv : (Fin 5→V) ≃ V×V×V×V×V where
  toFun f := (f 0,f 3,f 2,f 1,f 4)
  invFun x := ![x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b,c,d,e⟩; rfl

omit [Fintype V] [DecidableEq V] in
theorem forest_five_tape_weight (A : V→V→ℝ) (a b c d e : V) :
    forestCyclicTapeWeight A ![a,b,c,d,e]=A a b*A b c*A c d*A d e*A e a := by
  unfold forestCyclicTapeWeight
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero,mul_one]
  change A a b*(A b c*(A c d*(A d e*A e a)))=_
  ring

omit [Fintype V] [DecidableEq V] in
theorem forest_five_tape_injective_adj (G : SimpleGraph V)
    (hTF : NoTriangle G) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) :
    Function.Injective (![a,b,c,d,e] : Fin 5→V) := by
  have h01 := G.ne_of_adj hab
  have h12 := G.ne_of_adj hbc
  have h23 := G.ne_of_adj hcd
  have h34 := G.ne_of_adj hde
  have h04 := G.ne_of_adj (G.symm.symm _ _ hea)
  have h02 : a≠c := by intro H; subst c; exact hTF a d e hcd (G.symm.symm _ _ hea) hde
  have h03 : a≠d := by intro H; subst d; exact hTF a b c hab (G.symm.symm _ _ hcd) hbc
  have h13 : b≠d := by intro H; subst d; exact hTF a b e hab (G.symm.symm _ _ hea) hde
  have h14 : b≠e := by intro H; subst e; exact hTF b c d hbc (G.symm.symm _ _ hde) hcd
  have h24 : c≠e := by intro H; subst e; exact hTF a b c hab (G.symm.symm _ _ hea) hbc
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01 h) | exact False.elim (h01 h.symm)
    | exact False.elim (h02 h) | exact False.elim (h02 h.symm)
    | exact False.elim (h03 h) | exact False.elim (h03 h.symm)
    | exact False.elim (h04 h) | exact False.elim (h04 h.symm)
    | exact False.elim (h12 h) | exact False.elim (h12 h.symm)
    | exact False.elim (h13 h) | exact False.elim (h13 h.symm)
    | exact False.elim (h14 h) | exact False.elim (h14 h.symm)
    | exact False.elim (h23 h) | exact False.elim (h23 h.symm)
    | exact False.elim (h24 h) | exact False.elim (h24 h.symm)
    | exact False.elim (h34 h) | exact False.elim (h34 h.symm)

theorem forest_native_C5_as_walk_product (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) :
    forestInjectiveCycleWeight (n:=5) (forestAdjMatrix G)=
      ∑ a,∑ d,residualThreeWalks G a d*residualRawTwoWalks G d a := by
  let A := forestAdjMatrix G
  let W (a d c b e : V) : ℝ := if Function.Injective (![a,b,c,d,e] : Fin 5→V) then
    forestCyclicTapeWeight A ![a,b,c,d,e] else 0
  have hW (a d c b e : V) : W a d c b e=A a b*A b c*A c d*A d e*A e a := by
    unfold W
    rw [forest_five_tape_weight]
    by_cases hab : G.Adj a b <;> by_cases hbc : G.Adj b c <;> by_cases hcd : G.Adj c d <;>
      by_cases hde : G.Adj d e <;> by_cases hea : G.Adj e a
    · rw [ite_eq_left (forest_five_tape_injective_adj G hTF hab hbc hcd hde hea)]
    all_goals simp [A,forestAdjMatrix,hab,hbc,hcd,hde,hea]
  unfold forestInjectiveCycleWeight
  calc
    _ = ∑ p : V×V×V×V×V,W p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      refine Fintype.sum_equiv forestFinFiveEndsEquiv _ _ ?_
      intro f
      have hf : (![f 0,f 1,f 2,f 3,f 4] : Fin 5→V)=f :=
        (forestFinFiveEndsEquiv (V:=V)).left_inv f
      change _=(if Function.Injective (![f 0,f 1,f 2,f 3,f 4] : Fin 5→V) then
        forestCyclicTapeWeight A ![f 0,f 1,f 2,f 3,f 4] else 0)
      rw [hf]
    _ = _ := by
      simp only [Fintype.sum_prod_type,hW]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro d hd
      have hE : (∑ e,A d e*A e a)=residualRawTwoWalks G d a := by
        unfold residualRawTwoWalks
        calc
          _ = ∑ e∈neighbors G a,A d e := by
            rw [show neighbors G a=univ.filter (G.Adj a) from rfl,sum_filter]
            apply sum_congr rfl
            intro v hv
            have h : v∈neighbors G a↔G.Adj v a := by simp [neighbors,hostHits,G.adj_comm]
            by_cases hv' : G.Adj v a <;> simp [A,forestAdjMatrix,hv',G.adj_comm a v]
          _ = _ := forest_adj_degree_card (neighbors G a) G d
      simp_rw [show ∀ b c e,A a b*A b c*A c d*A d e*A e a=
        (A c d*(A b c*A a b))*(A d e*A e a) from fun _ _ _=>by ring,←mul_sum,hE,←sum_mul]
      congr 1
      rw [←forest_adj_kernel_pow_three_eq G d a]
      simp only [forestKernelIterate,forestKernelApply,forestPointAtom,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      apply sum_congr rfl
      intro c hc
      rw [←mul_sum]
      change A c d*(∑ b,A b c*A a b)=A d c*(∑ b,A c b*A b a)
      have hA (x y : V) : A x y=A y x := by
        unfold A forestAdjMatrix
        simp [G.adj_comm]
      rw [hA c d]
      congr 1
      apply sum_congr rfl
      intro b hb
      rw [hA b c,hA a b]

#print axioms forest_native_C5_as_walk_product
end
end JSP960.CriticalQuery.FixedSample
