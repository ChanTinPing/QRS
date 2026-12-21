module

public import SATEnergyStarTable
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


variable {Γ : SignedReports d} {ε C : ℝ} {M : ℕ}

def allowDamage (ε : ℝ) (M : ℕ) (N : ℕ) := if N ≤ M then ε else (N:ℝ)*log 2

def sizeControl (ε : ℝ) (M : ℕ) (C : ℝ) :=
  ∀ {d n : ℕ} {Γ : SignedReports d} (h : CountableFixed d Γ) (K : HalfReader d)
    (side : Fin n → Bool) (W : (Fin n → Bool) → Fin n → L d) (a : (Fin n → Bool) → ℝ),
    (∀ i,0 ≤ a i) → ∑ i,a i = 1 →
    damage h K side W a ≤ allowDamage ε M n + C * gap h K side W a

theorem control_sizes (ε : ℝ) (he : 0 < ε) (M : ℕ) : ∃ C,0 ≤ C ∧ sizeControl ε M C := by
  choose c hc ht using (fun n => global_modulus (Fin n → Bool) ε he)
  let C := ∑ n ∈ range (M+1), c n
  have hC : 0 ≤ C := sum_nonneg (fun n _ => hc n)
  refine ⟨C,hC,?_⟩
  intro d n Γ h K side W a ha ho
  have hg : 0 ≤ gap h K side W a :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (sum_nonneg fun _ _ => jointEventTV_nonneg ..)
  unfold allowDamage
  split
  next hn =>
    exact (ht n h K side W a ha ho).trans (by
      gcongr
      exact single_le_sum (f:=c) (fun j _ => hc j) (mem_range.mpr (Nat.lt_succ_of_le hn)))
  next =>
    have h₀ := full_cap h K side W a ha ho
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₀
    exact h₀.trans (le_add_of_nonneg_right (mul_nonneg hC hg))

theorem row_bill (h : CountableBayes d Γ) (hf : FreshTags)
    (A : VPost K ν) (B : CPost K κ) (hC : sizeControl ε M C)
    (s : Bool) (t : PublicType) (Z : (Fin t.1 → Bool) → Fin t.1 → Flag)
    (a : (Fin t.1 → Bool) → ℝ) (x : Trial t.1 (Q d)) (mask : (Fin t.1 → Bool) → ℝ)
    (hl : ∀ i,a i ≠ 0 → raw d s t (cutFlag d ∘ Z i) ≠ 0)
    (ℓ : Fin t.1 → Tag d (!s))
    (ht : ∀ i,a i ≠ 0 → tags (!s) (cutFlag d ∘ Z i) = ℓ)
    (hm : Matches x K.read (up s t) (fun i => cutFlag d ∘ Z i) id mask a)
    (hx : ∀ i,a i ≠ 0 → ∀ k, bitCost (x.x k) (x.r k) (x.q k) (i k) =
      flagBit A B (!s) (Z i k)) :
    (∑ i,a i * (starPrice Γ s t (cutFlag d ∘ Z i) - log (typeRate d s t).toReal)) ≤
    (∑ i,a i * ∑ k,(flow Γ A B (!s) (Z i k) + C * leak h.fixed K (!s) (Z i k))) +
      x.price id mask + allowDamage ε M t.1 := by
  let W := fun i => cutFlag d ∘ Z i
  have h₀ := compare_star h hf s t W ℓ hl ht (fresh_positive hf s t W ℓ a hm.one hl ht) hm
  have h₁ := hC h.fixed K.read (up s t) W a hm.nn hm.one
  have hr : (∑ i,a i * ∑ k,(flow Γ A B (!s) (Z i k) + C * leak h.fixed K (!s) (Z i k))) =
      (∑ i,a i * coin Γ (up s t) x (W i) i) + C * gap h.fixed K.read (up s t) W a := by
    rw [gap,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    rw [mul_left_comm C (a i),←mul_add]
    apply congrArg (a i * ·)
    unfold coin singleDifference wholeCost Trial.cost pathError
    rw [← sum_sub_distrib,←sum_add_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hx i hi k]
    rfl
  rw [hr]
  simp only [id_eq] at h₀
  exact h₀.trans (by linarith only [h₁])

#print axioms row_bill
end Response.SATModel.ReverseReport.Cavity
