module

public import CriticalQuerySeededReferenceUnread
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem eventProb_partition_by_key {Ω K : Type*} [Fintype Ω] [DecidableEq K]
    (P : FiniteLaw Ω) (f : Ω→K) (A : Ω→Prop) :
    eventProb P A = ∑ k∈univ.image f,eventProb P (fun x=>f x=k ∧ A x) := by
  classical
  unfold eventProb
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro k _ hk
    simp [show f x≠k from Ne.symm hk]
  · simp

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem seeded_reference_unread_extra_global
    (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i T : ℕ) (Z : Finset (Finset V)) (A : (↥Z→Bool)→Prop)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    let P := bitField (E:=Finset V) q hq hq1
    let Pin (x : Finset V→Bool) := A (fun e : ↥Z=>x e.val)
    let Bad (x : Finset V→Bool) :=
      (seededReferenceState R roots gate x i).found.card≤T ∧
        ∃ e∈seededReferenceUnreadEdges R roots gate i x Z,x e=true
    eventProb P (fun x=>Pin x∧Bad x)≤(T:ℝ)^2*q*eventProb P Pin := by
  dsimp only
  let P := bitField (E:=Finset V) q hq hq1
  let Pin (x : Finset V→Bool) := A (fun e : ↥Z=>x e.val)
  let F := seededReferenceTape R roots gate i
  let S (x : Finset V→Bool) := seededReferenceState R roots gate x i
  let D (x : Finset V→Bool) := seededReferenceUnreadEdges R roots gate i x Z
  let Bad (x : Finset V→Bool) := (S x).found.card≤T ∧ ∃ e∈D x,x e=true
  change eventProb P (fun x=>Pin x∧Bad x)≤(T:ℝ)^2*q*eventProb P Pin
  rw [eventProb_partition_by_key P F (fun x=>Pin x∧Bad x),eventProb_partition_by_key P F Pin,mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  have hS (y : Finset V→Bool) (h : F y=F x) : S y=S x := seededReferenceState_known R roots gate i y x h
  have hD (y : Finset V→Bool) (h : F y=F x) : D y=D x := by
    unfold D seededReferenceUnreadEdges
    change ((S y).found.powersetCard 2) \ (Z∪(F y).2.toFinset.image Prod.fst)=
      ((S x).found.powersetCard 2) \ (Z∪(F x).2.toFinset.image Prod.fst)
    rw [hS y h,h]
  by_cases hSize : (S x).found.card≤T
  · have hEq : (fun y=>F y=F x∧Pin y∧Bad y)=(fun y=>(F y=F x∧Pin y)∧ ∃ e∈D x,y e=true) := by
      funext y
      apply propext
      by_cases h : F y=F x
      · simp only [h,true_and,Bad,hS y h,hD y h,hSize]
      · simp [h]
    rw [hEq]
    exact seeded_reference_unread_extra_charge R roots gate i T x Z A hSize q hq hq1
  · have hEq : (fun y=>F y=F x∧Pin y∧Bad y)=(fun _=>False) := by
      funext y
      apply propext
      by_cases h : F y=F x
      · simp only [h,true_and,Bad,hS y h,hSize,false_and,and_false]
      · simp [h]
    rw [hEq]
    have h0 : eventProb P (fun _=>False)=0 := by simp [eventProb]
    rw [h0]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hq) (eventProb_nonneg _ _)

#print axioms seeded_reference_unread_extra_global
end
end JSP960.CriticalQuery.FixedSample
