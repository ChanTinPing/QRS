module

public import RegularShort
public import Response.Regular.CycleScale
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-! Exact mixed binomial moments of families of socket patterns.
Unions count shared prescribed edges once. Inconsistent prescriptions
contribute zero. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit
open Equiv
variable {S : Type} [Fintype S] [DecidableEq S]
    (τ : S → S) (hi : Function.Involutive τ) (hf : ∀ i, τ i ≠ i)

abbrev Pins (S : Type) := Finset (S × S)

def fits (σ : Perm S) (P : Pins S) := ∀ e ∈ P, mate τ σ e.1 = e.2

def oriented (P : Pins S) := ∀ e ∈ P, e.swap ∉ P

include hi hf in
omit [Fintype S] [DecidableEq S] in
private theorem nodup_of_holds (σ : Perm S) (L : List (S × S))
    (hL : L.Nodup) (ho : ∀ e ∈ L, e.swap ∉ L) (h : holds τ L σ) :
    (endpoints L).Nodup := by
  have inv : Function.Involutive (mate τ σ) := by
    intro i
    simp [mate, hi _]
  have free (i) : mate τ σ i ≠ i := fun e => hf (σ.symm i) (by simpa [mate] using congrArg σ.symm e)
  induction L with
  | nil => simp [endpoints]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp hL
    obtain ⟨he,hs⟩ := (holds_cons τ a b l σ).mp h
    have hr : (b,a) ∉ l := fun hba => ho (a,b) (by simp) (List.mem_cons_of_mem _ hba)
    have hl := ih nd (fun f h1 h2 => ho f (List.mem_cons_of_mem _ h1)
      (List.mem_cons_of_mem _ h2)) hs
    have outside : a ∉ endpoints l := by
      intro ha
      obtain ⟨⟨c,d⟩,hcd,hac⟩ := List.mem_flatMap.mp ha
      have ht : mate τ σ c = d := hs _ hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hac
      rcases hac with rfl | rfl
      · rw [he] at ht
        exact hn (ht.symm ▸ hcd)
      · have : c = b := (inv c).symm.trans ((congrArg (mate τ σ) ht).trans he)
        exact hr (this ▸ hcd)
    have hb := mate_free τ hi hf hs outside
    rw [he] at hb
    change (a :: b :: endpoints l).Nodup
    exact List.nodup_cons.mpr ⟨by simp [outside, show a ≠ b from fun h => free a (he.trans h.symm)],
      List.nodup_cons.mpr ⟨fun h => hb (List.mem_cons_of_mem _ h),hl⟩⟩

def pinCost (P : Pins S) : ℝ :=
  if (endpoints P.toList).Nodup then
    ∏ j ∈ range P.card, ((Fintype.card S : ℝ) - (2*j+1))⁻¹ else 0

include hi hf in
theorem pin_average (P : Pins S) (ho : oriented P) :
    (∑ σ : Perm S, if fits τ σ P then (Fintype.card (Perm S) : ℝ)⁻¹ else 0) = pinCost P := by
  have he (σ) : fits τ σ P ↔ holds τ P.toList σ := by simp [fits,holds]
  unfold pinCost
  split
  next hd =>
    have hp := pin_probability τ hi hf P.toList hd
    simp_rw [he]
    simpa only [pinCount, div_eq_mul_inv, sum_mul, ite_mul, one_mul, zero_mul,
      length_toList] using hp
  next hd =>
    refine sum_eq_zero fun σ _ => ite_eq_right fun h => ?_
    exact hd (nodup_of_holds τ hi hf σ _ P.nodup_toList
      (by simpa only [oriented, mem_toList] using ho) ((he σ).mp h))

variable {I : Type} [Fintype I] [DecidableEq I] (C : I → Finset (Pins S))

def occurrences (σ : Perm S) (i : I) := ((C i).filter (fits τ σ)).card

omit [Fintype I] [DecidableEq I] in
private theorem choose_count (σ : Perm S) (i : I) (k : ℕ) :
    ((occurrences τ C σ i).choose k : ℝ) =
    ∑ A ∈ (C i).powersetCard k, if ∀ P ∈ A, fits τ σ P then (1:ℝ) else 0 := by
  have he : ((C i).filter (fits τ σ)).powersetCard k =
      ((C i).powersetCard k).filter (fun A => ∀ P ∈ A, fits τ σ P) := by
    ext A
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨ha,hk⟩
      exact ⟨⟨fun _ h => (mem_filter.mp (ha h)).1,hk⟩,fun _ h => (mem_filter.mp (ha h)).2⟩
    · rintro ⟨⟨ha,hk⟩,hf'⟩
      exact ⟨fun P h => mem_filter.mpr ⟨ha h,hf' P h⟩,hk⟩
  rw [← sum_filter, ← he, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  rfl

def bundle (A : I → Finset (Pins S)) : Pins S :=
  univ.biUnion fun i => (A i).biUnion id

omit [DecidableEq I] in
private theorem prod_fits (σ : Perm S) (A : I → Finset (Pins S)) :
    (∏ i, if ∀ P ∈ A i, fits τ σ P then (1:ℝ) else 0) =
      if fits τ σ (bundle A) then 1 else 0 := by
  have he : fits τ σ (bundle A) ↔ ∀ i, ∀ P ∈ A i, fits τ σ P := by
    constructor
    · intro h i P hP e he
      exact h e (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨P,hP,he⟩⟩)
    · intro h e he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      obtain ⟨P,hP,hE⟩ := mem_biUnion.mp hi
      exact h i P hP e hE
  rw [he]
  split
  next h => exact prod_eq_one fun i _ => ite_eq_left (h i)
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

include hi hf in
/-- Each selection contributes its union's matching probability.
Selecting distinct candidates does not require disjoint vertex sets. -/
theorem moment (ho : oriented (bundle C)) (k : I → ℕ) :
    (∑ σ : Perm S, (Fintype.card (Perm S) : ℝ)⁻¹ *
        ∏ i, ((occurrences τ C σ i).choose (k i) : ℝ)) =
    ∑ A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)), pinCost (bundle A) := by
  simp_rw [choose_count τ C, prod_univ_sum, prod_fits, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => pin_average τ hi hf (bundle A) ?_
  have hsub : bundle A ⊆ bundle C := by
    intro e he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    obtain ⟨P,hP,hE⟩ := mem_biUnion.mp h
    have hc := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)).1 hP
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨P,hc,hE⟩⟩
  exact fun e he hs => ho e (hsub he) (hsub hs)

#print axioms moment
#print axioms pin_average
end Response.Regular.PairingLimit
