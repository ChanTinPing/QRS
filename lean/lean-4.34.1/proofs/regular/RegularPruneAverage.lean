module

public import RegularPruneDefs
public import RegularPruneTails
@[expose] public section

/-! Local failures have uniformly vanishing relative mass. Changes of
linear size are charged separately against the absolute expansion estimate. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual Twin SelfClass

variable {k d j n m : ℕ} {p η δ ρ : ℝ} {g : FixedInput (Fin k) d p}

private theorem bad_union {I : Type} (s : Finset I) (a b c e : I → Prop)
    (h : ∀ i, e i ↔ ¬ (a i ∧ b i ∧ c i)) :
    ((s.filter e).card:ℝ) ≤
      (s.filter fun i => ¬a i).card + ((s.filter fun i => ¬b i).card:ℝ) +
      (s.filter fun i => ¬c i).card := by
  simp only [card_filter,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  specialize h i
  split_ifs <;> first | norm_num1; done | tauto

private def localTest (S : Settings k d j δ ρ) (G : Graph (Fin n) d)
    (y : Msg (Fin n) k d) (h : Fin n → Option (Fin k)) :=
  enough G y h (isolatedFloor k n) ∧ smallBlocks G y ((S.τ*n)^2/(2*k)) ∧
  Coloured.sparseAt G S.L (S.α*n)

private theorem separate (S : Settings k d j δ ρ) (φ : Fin m × Bool ≃ socket n (d+1))
    (X : Finset (Fin n → Star k (d+1))) :
    testedMean φ X (fun σ y h => ¬ checks S (groupedNet φ σ) y h) ≤
      testedMean φ X (fun σ y h => ¬ localTest S (groupedNet φ σ) y h) +
      testedMean φ X (fun σ y h =>
        ¬ NoLargeChanges (groupedNet φ σ) y h k δ (radius S.α n)) := by
  rw [testedMean,testedMean,testedMean,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  simp only [card_filter,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> first | norm_num1; done | unfold checks localTest at *; tauto

private def localPrice (S : Settings k d j δ ρ) (p η : ℝ) (n : ℕ) :=
  4000*(k:ℝ)/n + Residual.constant k d p η*n/((S.τ*n)^2/(2*k)) +
    2*(Coloured.branches ((d:ℝ)+1) (2*S.L)/Coloured.density k)/(S.α*n)

set_option maxHeartbeats 250000 in
private theorem charge_local (S : Settings k d j δ ρ) (φ : Fin m × Bool ≃ socket n (d+1))
    (X : Finset (Fin n → Star k (d+1))) (hk : 0 < k) (hn : 0 < n)
    (reg : ∀ x ∈ X, RegularTape g η x)
    (light : ∀ x ∈ X, Light Prod.fst (join x) (wilds x) (size x))
    (iso : ∀ x ∈ X,
      (((pairs φ x).filter fun σ => (isolated φ σ x).card < isolatedFloor k n).card:ℝ) ≤
        (4000*k/n) * (pairs φ x).card)
    (sparse : ∀ x ∈ X,
      (((pairs φ x).filter fun σ => ¬ Coloured.sparseAt (groupedNet φ σ) S.L (S.α*n)).card:ℝ) ≤
        (2*(Coloured.branches ((d:ℝ)+1) (2*S.L)/Coloured.density k)/(S.α*n)) * (pairs φ x).card) :
    testedMean φ X (fun σ y h => ¬ localTest S (groupedNet φ σ) y h) ≤
      localPrice S p η n * testedMean φ X (fun _ _ _ => True) := by
  refine transfer φ X (fun x hx => (reg x hx).live) _ ?_
  intro x hx
  have block := block_bound φ (reg x hx) (light x hx)
    (show 0 < (S.τ*n)^2/(2*k:ℝ) by have := S.tp; positivity)
  rw [Fintype.card_fin] at block
  rw [localPrice,add_mul,add_mul]
  refine le_trans (bad_union (pairs φ x)
    (fun σ => enough (groupedNet φ σ) (outTape x) (centreTape x) (isolatedFloor k n))
    (fun σ => smallBlocks (groupedNet φ σ) (outTape x) ((S.τ*n)^2/(2*k)))
    (fun σ => Coloured.sparseAt (groupedNet φ σ) S.L (S.α*n))
    (fun σ => ¬ localTest S (groupedNet φ σ) (outTape x) (centreTape x)) (fun _ => Iff.rfl)) ?_
  refine add_le_add (add_le_add (le_trans ?_ (iso x hx)) block) (sparse x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  obtain ⟨hit,fail⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hit,lt_of_not_ge (fun ge =>
    fail ⟨isolated φ σ x,ge,isolated_valid φ σ x⟩)⟩

theorem local_failures (C : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) d p, ∀ η, exp η-1 ≤ δ/2 →
      ∀ {j ρ} (S : Settings k d j δ ρ) (c : ℝ), 0 < c → ∀ᶠ n : ℕ in atTop,
      ∀ m (φ : Fin m × Bool ≃ socket n (d+1)) (X : Finset (Fin n → Star k (d+1))),
      (∀ x ∈ X, RegularTape g η x) →
      (∀ x ∈ X, Light Prod.fst (join x) (wilds x) (size x)) →
      testedMean φ X (fun σ y h => ¬ checks S (groupedNet φ σ) y h) ≤
        c * testedMean φ X (fun _ _ _ => True) +
        testedMean φ X (fun σ y h =>
          ¬ NoLargeChanges (groupedNet φ σ) y h k δ (radius S.α n)) := by
  filter_upwards [iso_bound C hd hu,eventually_ge_atTop (6:ℕ)] with k iso hk
  intro d p win input g η small j ρ S c hc
  have he : η ≤ 1 := by linarith only [hu,small,add_one_le_exp η]
  filter_upwards [iso d p win input g η small,sparse_bound hk d input g he S.L,
    Twin.errors S (Residual.constant k d p η) hc,eventually_gt_atTop (0:ℕ)] with n i s h hn
  intro m φ X reg light
  have a := S.ap
  have u := charge_local S φ X (by omega) hn reg light
    (fun x hx => i φ x (Fintype.card_fin _) (reg x hx))
    (fun x hx => s φ x (reg x hx) (Fintype.card_fin _) (by positivity))
  refine (separate S φ X).trans (add_le_add (u.trans ?_) le_rfl)
  apply mul_le_mul_of_nonneg_right _ (by unfold testedMean; positivity)
  unfold localPrice
  exact ((le_add_of_nonneg_right (exp_pos _).le).trans h).trans (half_le_self hc.le)

#print axioms local_failures
end Response.Regular.PairingLimit.Planted
