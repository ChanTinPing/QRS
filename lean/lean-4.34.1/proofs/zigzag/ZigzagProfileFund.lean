module

public import ZigzagProfileRows
public import ZigzagProfileUniform
@[expose] public section

/-! The actual finite weighted colouring trial, with its full short
and long pair sums, on every graph outside the separation exception. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b m : ℕ} {G : Graph n} {v ε : ℝ}

theorem fund (hs : Witness.LowSetup n b 0.18 v ε) (hu : Uniform n b ε)
    (hm : 10000*m*(b+1) ≤ n) (hg : G ∉ Distance.exceptional n b) :
    Funded G b m ((n:ℝ)^v/2) (2*(ε+4/Witness.charge n)+(ε+ε)) := by
  intro k hk q hh hp
  have hb := hk.1.size
  have hb' : 2 ≤ b := by omega
  have hm' := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right m
    (show 20 ≤ 10000 by decide))).trans hm
  have hd := dimensions hm' hk hh
  obtain ⟨f,hf,hr,A,p⟩ := trials hd hm hp
  have ht := hu _ _ (admissible_of_batch hd hm hk hh hf hr)
  let x := sites n b q
  let θ := theta x b f
  let β := beta x b f
  let H := (n:ℝ)^(0.18:ℝ)
  let gate (i : batch G b m q) (σ : (A i).Site) :=
    screen ((A i).blocksAt σ) (A i).V (b-1) θ β H
  have hn := card_pos.mpr hh
  let j : batch G b m q := ⟨hh.choose,hh.choose_spec⟩
  have hx : (n:ℝ) ≤ 2*x := (p j).big
  have hx' : x ≤ n := by
    have hv := card_le_univ (A j).V
    rw [Fintype.card_fin,(p j).size] at hv
    exact hv
  refine Budget.of_profiles A (fun i => (p i).weights)
    (fun _ => ((batch G b m q).card:ℝ)⁻¹) (fun _ => by positivity) ?_
    hs.geom hs.slot (hs.ready.wide hx hx') (fun i => (p i).shape) (fun i => (p i).profile)
    (fun i => ((p i).data hb').sub) (fun i => (p i).size) (fun i => (p i).volume)
    (fun i l => (p i).same (p l)) (hs.ready.cut hx) gate
    (theta_nn _ _ hb' f) (beta_nn _ _ f) (exp_pos H).le (fun _ _ _ h => h) ?_ ?_
    (Row.neighbors p hb hm hg) ?_
  · rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  · intro i σ
    exact ht.first _ _ _ (((p i).data hb').moved σ.symm)
  · intro i l Ω h1 h2
    exact Trial.shortCost_le (A i) (A l) (p i).size (p l).size Ω
      (ht.sparse _ _ _ _ _ _ ((p i).data hb') ((p l).data hb')
        (Witness.level_room x (b-1)) Ω h1 h2)
  intro i
  apply hs.ready.long (p i).shape.size _ hn
  · have h0 : 0 ≤ (n:ℝ)^v := by positivity
    linarith only [(p i).mass,h0]
  rw [(p i).volume]
  exact hx

#print axioms fund
end Response.Zigzag.Replica.Profile
