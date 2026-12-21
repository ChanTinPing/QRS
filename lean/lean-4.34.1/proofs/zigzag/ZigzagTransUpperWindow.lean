module

public import ZigzagTransOverhead
public import ZigzagTransWeightRate
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

open Filter

theorem complete_bound (w : Wide n) (p : Placement V P H b k)
    (hs : S ⊆ V) (sz : (S.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ))
    (τ : Equiv.Perm V) (Ω : Finset (Equiv.Perm V)) (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (ha : ∀ σ ∈ Ω, admissible H (rename σ.symm P) (holeLimit n)) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal (rename σ.symm P) ∩ H).card) ≤
      (V.card-S.card).factorial * exp (mean V P H+overhead n b) *
        (2:ℝ)^exposed (rename τ.symm P) S H := by
  obtain ⟨hh,hm,_⟩ := remaining_size w p sz
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr w.large
  have h : 0 < remaining V S := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have c := completion p.part hs τ Ω fix ha h hm p.degree
  rw [inter_eq_left.mpr p.sub] at c
  exact c.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cost_le w p sz)) (by positivity)) (by positivity))

theorem normalizer_upper (p : Placement V P H b k) (w : Wide n) :
    weightSum V P H (holeLimit n) ≤ V.card.factorial*exp (mean V P H+overhead n b) := by
  have h := complete_bound w p (empty_subset V) (by rw [card_empty,Nat.cast_zero]; positivity)
    (Equiv.refl _) (good V P H (holeLimit n)) (fun _ _ _ hv => (notMem_empty _ hv).elim)
    (fun _ ha => (mem_filter.mp ha).2)
  simpa only [weightSum,card_empty,Nat.sub_zero,exposed,inside,empty_product,filter_empty,
    inter_empty,pow_zero,mul_one] using h

theorem overhead_rate {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    OrderAt u (fun i => overhead (u i) (a i)) (-0.17) := by
  have hn := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have L := (hn.power 1.35).mul (c.mul (hn.mul (h.small.nat 2)))
  have x := hn.div c
  have s := hn.power 0.45
  have m := s.add (c.mul (hn.power 0.4)) h.large
  have g := (L.mul ((c.mul hn).mul m)).div (x.nat 4)
  have a := (s.mul (hn.power 0.38)).mul (h.small.div x)
  convert g.add a h.large using 1 <;> first | rfl | norm_num [max_def]
#print axioms normalizer_upper

end Response.Zigzag.Replica.FibreRepair.Transition
end
