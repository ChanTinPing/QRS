module

public import TerminalDegreeLateEnergyRawC4DegreePaths
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem raw_sum_erase_two (f : V→ℝ) (a b : V) (hab : a≠b) :
    (∑ c∈(univ.erase a).erase b,f c)=∑ c,f c-(f a+f b) := by
  have h := sum_erase_add (s:=univ.erase a) (f:=f) (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)
  have h' := sum_erase_add (s:=univ) (f:=f) (mem_univ a)
  linarith only [h,h']

theorem raw_c4_adjacent_edge_sector (A : V→V→Bool)
    (h0 : ∀ a,A a a=false) (hS : ∀ a b,A a b=A b a) :
    let n := (Fintype.card V)
    c4Quad (fun a b c _=>c4Adj01 A a b*c4Adj01 A b c) =
    ((n-3:ℕ):ℝ)*((∑ a,(observedDegree A a)^2)-∑ a,observedDegree A a) := by
  intro n
  rw [c4Quad_const_last (n:=n) rfl]
  congr 1
  let x := c4Adj01 A
  have hx (a b : V) : x a b=x b a := by unfold x c4Adj01; rw [hS a b]
  have H (a : V) :
      (∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,x a b*x b c)=
      ∑ b,x a b*(observedDegree A b-1) := by
    have hI (b : V) (hb : b∈univ.erase a) :
        (∑ c∈(univ.erase a).erase b,x a b*x b c)=x a b*(observedDegree A b-1) := by
      rw [←mul_sum,show (∑ c∈(univ.erase a).erase b,x b c)=
          observedDegree A b-x b a from raw_adj_sum_erase_two_other a b (mem_erase.mp hb).1.symm (h0 b),hx b a]
      by_cases h : A a b=true <;> simp [x,c4Adj01,h]
    rw [sum_congr rfl hI]
    simp [x,c4Adj01,h0 a]
  change (∑ a,∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,x a b*x b c)=_
  simp_rw [H]
  rw [sum_comm]
  have hColumn (b : V) : (∑ a,x a b)=observedDegree A b := by
    calc
      _ = ∑ a,x b a := sum_congr rfl (fun a _=>hx a b)
      _ = _ := raw_adj_at_observed_degree A b
  simp_rw [←sum_mul,hColumn]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  ring

theorem raw_c4_opposite_edge_sector (A : V→V→Bool)
    (h0 : ∀ a,A a a=false) (hS : ∀ a b,A a b=A b a) :
    let D := ∑ a,observedDegree A a
    c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A c d)=
      D^2-4*(∑ a,(observedDegree A a)^2)+2*D := by
  intro D
  let x := c4Adj01 A
  let d := observedDegree A
  have hx (a b : V) : x a b=x b a := by unfold x c4Adj01; rw [hS a b]
  have hRow (a : V) : (∑ b,x a b)=d a := raw_adj_at_observed_degree A a
  have hCol (a : V) : (∑ b,x b a)=d a := (sum_congr rfl (fun b _=>hx b a)).trans (hRow a)
  have hZero (a : V) : x a a=0 := by simp [x,c4Adj01,h0 a]
  have hSq (a b : V) : (x a b)^2=x a b := by cases h : A a b <;> norm_num [x,c4Adj01,h]
  have H (a b : V) (hab : a≠b) :
      (∑ c∈(univ.erase a).erase b,∑ z∈((univ.erase a).erase b).erase c,x c z) =
        D-2*d a-2*d b+2*x a b := by
    let S : Finset V := (univ.erase a).erase b
    have hIn (c : V) (hc : c∈S) : (∑ z∈S.erase c,x c z)=d c-(x c a+x c b) := by
      have he := sum_erase_add (s:=S) (f:=x c) hc
      rw [hZero,add_zero] at he
      rw [he,raw_sum_erase_two _ a b hab,hRow]
    rw [sum_congr rfl hIn,sum_sub_distrib,sum_add_distrib,
      raw_sum_erase_two d a b hab,raw_sum_erase_two (fun c=>x c a) a b hab,
      raw_sum_erase_two (fun c=>x c b) a b hab,hCol,hCol,hZero,hZero,hx b a]
    dsimp [D,d]
    ring
  rw [c4Quad_as_consecutive_erases]
  have hEval (a : V) :
      (∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,∑ z∈((univ.erase a).erase b).erase c,x a b*x c z)
      =∑ b,x a b*(D-2*d a-2*d b+2*x a b) := by
    have hE (b : V) (hb : b∈univ.erase a) : (∑ c∈(univ.erase a).erase b,∑ z∈((univ.erase a).erase b).erase c,x a b*x c z)=x a b*(D-2*d a-2*d b+2*x a b) := by
      simp only [←mul_sum]
      rw [H a b (mem_erase.mp hb).1.symm]
    rw [sum_congr rfl hE]
    simp [x,c4Adj01,h0 a]
  change (∑ a,∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,
    ∑ z∈((univ.erase a).erase b).erase c,x a b*x c z)=_
  simp_rw [hEval]
  have hExpand (a b : V) :
      x a b*(D-2*d a-2*d b+2*x a b)=
      D*x a b-2*d a*x a b-2*(x a b*d b)+2*x a b := by
    nlinarith only [hSq a b]
  simp_rw [hExpand,sum_add_distrib,sum_sub_distrib,←mul_sum,hRow]
  have hD : (∑ a,d a)=D := rfl
  have hTu : (∑ a,∑ b,x a b*d b)=∑ b,(d b)^2 := by
    rw [sum_comm]
    simp_rw [←sum_mul,hCol,pow_two]
  rw [hTu,hD]
  have hS' : (∑ a,2*d a*d a)=2*(∑ a,(d a)^2) := by simp only [mul_sum,pow_two,mul_assoc]
  rw [hS']
  dsimp [d]
  ring

#print axioms raw_c4_adjacent_edge_sector
#print axioms raw_c4_opposite_edge_sector
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
