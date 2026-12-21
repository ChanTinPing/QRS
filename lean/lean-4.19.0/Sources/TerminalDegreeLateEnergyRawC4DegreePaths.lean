module

public import TerminalDegreeLateEnergyRawC4OrdinalCounts
public import TerminalDegreeLateEnergyRawC4DegreeProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem raw_adj_at_observed_degree (A : V→V→Bool) (a : V) :
    (∑ b,c4Adj01 A a b)=observedDegree A a := rfl

theorem raw_adj_sum_erase {A : V→V→Bool} (a : V) (h : A a a=false) :
    (∑ b∈univ.erase a,c4Adj01 A a b)=observedDegree A a := by
  have H := Finset.sum_erase_add (s:=univ) (f:=c4Adj01 A a) (mem_univ a)
  rw [raw_adj_at_observed_degree] at H
  simpa [c4Adj01,h] using H

theorem raw_adj_sum_erase_two {A : V→V→Bool} (a b : V) (hab : a≠b)
    (h0 : A a a=false) :
    (∑ c∈(univ.erase a).erase b,c4Adj01 A a c)=observedDegree A a-c4Adj01 A a b := by
  have H := Finset.sum_erase_add (s:=univ.erase a) (f:=c4Adj01 A a)
    (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)
  rw [raw_adj_sum_erase a h0] at H
  linarith only [H]

theorem raw_adj_sum_erase_two_other {A : V→V→Bool} (a b : V) (hab : a≠b)
    (h0 : A b b=false) :
    (∑ c∈(univ.erase a).erase b,c4Adj01 A b c)=observedDegree A b-c4Adj01 A b a := by
  rw [show ((univ : Finset V).erase a).erase b=(univ.erase b).erase a by
    ext c; simp only [mem_erase,mem_univ,and_true]; tauto]
  exact raw_adj_sum_erase_two b a hab.symm h0

/-- The root edge is in the middle of the path. Loops and a live triangle
are the only places where choosing two other neighbors could fail to give a
simple three-edge path. -/
theorem raw_triangleFree_3path_degree_product (A : V→V→Bool)
    (h0 : ∀ a,A a a=false) (hS : ∀ a b,A a b=A b a)
    (hTF : ∀ a b c,a≠b→a≠c→b≠c→A a b=true→A b c=true→A a c=false) :
    c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A b c*c4Adj01 A c d) =
      ∑ a,∑ b,c4Adj01 A a b*(observedDegree A a-1)*(observedDegree A b-1) := by
  let x := c4Adj01 A
  have hX (a b : V) : x a b=x b a := by unfold x c4Adj01; rw [hS a b]
  have H := c4Quad_rotate (fun a b c d=>x d a*x a b*x b c)
  change c4Quad (fun a b c d=>x a b*x b c*x c d)=_ 
  rw [H,c4Quad_as_consecutive_erases]
  apply sum_congr rfl
  intro a _
  have hAll (b : V) (hb : b∈univ.erase a) :
      (∑ c∈(univ.erase a).erase b,∑ d∈((univ.erase a).erase b).erase c,x d a*x a b*x b c)=
        x a b*(observedDegree A a-1)*(observedDegree A b-1) := by
    by_cases hAB : A a b=true
    · have hab : a≠b := (mem_erase.mp hb).1.symm
      let S : Finset V := (univ.erase a).erase b
      have H (c : V) (hc : c∈S) :
          (∑ d∈S.erase c,x d a*x a b*x b c) =
            (observedDegree A a-1)*(x b c) := by
        by_cases hBC : A b c=true
        · have hac : a≠c := (mem_erase.mp (mem_erase.mp hc).2).1.symm
          have hbc : b≠c := (mem_erase.mp hc).1.symm
          have hxAB : x a b=1 := by simp [x,c4Adj01,hAB]
          have hxAC : x a c=0 := by simp [x,c4Adj01,hTF a b c hab hac hbc hAB hBC]
          have hD := Finset.sum_erase_add (s:=S) (f:=x a) hc
          rw [hxAC,add_zero] at hD
          have hE : (∑ d∈S,x a d)=observedDegree A a-1 := by
            rw [show (∑ d∈S,x a d)=observedDegree A a-x a b from raw_adj_sum_erase_two a b hab (h0 a),hxAB]
          simp_rw [hX _ a,hxAB,mul_one,←sum_mul,hD,hE]
        · simp [x,c4Adj01,hBC]
      rw [sum_congr rfl H,←mul_sum]
      have hB : (∑ c∈S,x b c)=observedDegree A b-1 := by
        rw [show (∑ c∈S,x b c)=observedDegree A b-x b a from raw_adj_sum_erase_two_other a b hab (h0 b),hX b a]
        simp [x,c4Adj01,hAB]
      rw [hB]
      simp [x,c4Adj01,hAB]
    · simp [x,c4Adj01,hAB]
  rw [sum_congr rfl hAll]
  simp [x,c4Adj01,h0 a]

#print axioms raw_triangleFree_3path_degree_product
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
