module

public import ZigzagMenuPaid
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

open Tilt Replica.Profile
variable {m : ℕ} {G : Graph n} {ε : ℝ}

theorem pass (hs : Witness.LowSetup n b 0.22 0.25 ε)
    (hs' : Witness.LowSetup n b 0.22 0.5 ε)
    (cost : 1 + 2*(n:ℝ)^(0.21:ℝ) ≤ (n:ℝ)^(0.22:ℝ))
    (gap : (n:ℝ)^(0.4:ℝ) + (n:ℝ)^(0.25:ℝ) ≤ (n:ℝ)^(0.5:ℝ))
    (hq : Qualified G b ε) (hm : 10000*m*(b+1) ≤ n)
    (hg : G ∉ Distance.exceptional n b) :
    Succeeds G b m 0 ((n:ℝ)^(0.25:ℝ)/2) (8*ε) := by
  intro k hk q hh hp
  have hb := hk.1.size
  have hb' : 2 ≤ b := by omega
  have hm' := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right m
    (show 20 ≤ 10000 by decide))).trans hm
  have hd := dimensions hm' hk hh
  obtain ⟨f,hf,hr,A,p⟩ := trials hd hm hp
  let x := sites n b q
  have hn := card_pos.mpr hh
  let j : batch G b m q := ⟨hh.choose,hh.choose_spec⟩
  have hx : (n:ℝ) ≤ 2*x := (p j).big
  have hx' : x ≤ n := by
    have hv := card_le_univ (A j).V
    rw [Fintype.card_fin,(p j).size] at hv
    exact hv
  have hcost (i : batch G b m q) :
      Paid (A i).P (b-1) (Witness.charge n) (2/(batch G b m q).card) ε := by
    refine paid_budget hs.ready hs'.ready cost gap (p i).shape.size ?_ hn ?_
    · rw [(p i).volume];exact hx
    have h0 : 0 ≤ (n:ℝ)^(0.25:ℝ) := by positivity
    linarith only [(p i).mass,h0]
  have result := hq A (fun _ => ((batch G b m q).card:ℝ)⁻¹) (fun _ => by positivity)
    (by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)])
    hs.geom hs.slot (hs.ready.wide hx hx') (fun i => (p i).shape) (fun i => (p i).profile)
    (fun i l => (p i).same (p l)) (hs.ready.cut hx)
    (fun i => (p i).data hb') (admissible_of_batch hd (by exact hm) hk hh hf hr)
    (Row.neighbors p hb hm hg) hcost
  exact (result.bound hb').trans (mul_le_mul_of_nonneg_left
    (by linarith only [hs.ready.loss,show 8 / Witness.charge n = 2*(4 / Witness.charge n) by ring]) (Nat.cast_nonneg _))

#print axioms pass
end Response.Zigzag.Replica.FibreRepair.Transition
