module

public import ZigzagMenuLong
public import ZigzagPlacementForcedGraph
public import Response.Zigzag.Discrepancy
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

theorem normalize {x f l : ℕ} (hx : 2 ≤ x) (hn : n ≤ 2*x)
    (hm : 32*(n:ℝ)*b*maxHoles n ≤ (n:ℝ)^3)
    (hf : (f:ℝ) ≤ n*(b:ℝ)) (hl : (l:ℝ) ≤ maxHoles n) :
    (f:ℝ)*l/x.choose 2 ≤ (((l*(2*f):ℕ):ℝ) * markOdds x) + 1 := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have he : (n:ℝ)^3 ≤ (2*(x:ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  have hc : 2*(f:ℝ)*l ≤ (x:ℝ)^2*(x-1) := by
    linarith only [hm,he,mul_le_mul hf hl (Nat.cast_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hx' (sq_nonneg (x:ℝ))]
  have ht : 0 < (x:ℝ)-1 := by linarith
  rw [Nat.cast_choose_two,markOdds,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [hc]

theorem typical_mean (h : Peak u B (4/3)) :
    ∃ bad : ∀ i, Finset (Graph (u i)), rare bad ∧ ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ bad i →
      ∀ V P k, Placement V P (Zigzag.holes (seen G (B i)) ∩ inside V) (B i) k →
      949*(u i) ≤ 1000*V.card →
      ((internal P).card:ℝ)*Uniform.intensity (u i) (B i) -
        mean V P (Zigzag.holes (seen G (B i)) ∩ inside V) ≤ (u i:ℝ)^(0.21:ℝ) := by
  have hr := Uniform.residual h rfl (show (0:ℝ)<0.02 by norm_num)
  refine ⟨_,hr,?_⟩
  have hn := OrderAt.base h.large
  have hs := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ)<32)).mul hn).mul h.small).mul
    (hn.power 1.35)).smaller (hn.nat 3) h.large (by norm_num)
  have ht := ((hn.power (1/6+0.02)).add (OrderAt.fixed h.large zero_lt_one) h.large).smaller
    (hn.power 0.21) h.large (by norm_num)
  filter_upwards [hs,ht,h.large.eventually (eventually_ge_atTop 4)]
    with i hs' ht' hu G hg V P k hp hv
  have hw : (internal P).card ≤ u i*B i := by
    have ha := hp.part
    obtain ⟨h₁,_,_,h₂⟩ := mem_filter.mp ha
    exact_mod_cast internal_card_bound (b:=B i) (fun S hS T hT => h₂ S hS T hT)
      (fun S hS => (mem_Ico.mp (mem_filter.mp (mem_powerset.mp h₁ hS)).2).2.le)
  have he := normalize (by omega : 2 ≤ V.card) (by omega : u i ≤ 2*V.card)
    (b:=B i) hs'.le (f:=(internal P).card) (by exact_mod_cast hw) hp.count
  have ha : |((internal P).card:ℝ)*(Zigzag.holes (seen G (B i)) ∩ inside V).card /
      V.card.choose 2 - Uniform.intensity (u i) (B i)*(internal P).card| < (u i:ℝ)^(1/6+0.02:ℝ) :=
    lt_of_not_ge fun a => hg (mem_filter.mpr ⟨mem_univ _,V,by omega,_,hw,a⟩)
  unfold mean
  linarith only [he,(abs_lt.mp ha).1,ht']

#print axioms typical_mean
end Response.Zigzag.Replica.FibreRepair.Transition
