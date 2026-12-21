module

public import ZigzagRepairNextHighUniform
public import ZigzagRepairNextHighRows
public import ZigzagRepairNextHighLong
@[expose] public section

/-! The high-side weighted trial with full-count truncation surcharge. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

variable {u B X : ℕ → ℕ} {δ d ζ v ε : ℝ}

theorem high_space {t : ℝ} (loss : (count b G:ℝ)*b ≤ t) (hh : (batch G b 0 q).Nonempty) :
    (n:ℝ)-t ≤ sites n b q := by
  obtain ⟨T,hT⟩ := hh
  have a := mem_menu (mem_batch.mp hT).1
  have r : T.1.card ≤ count b G :=
    card_le_card (a.1.trans (show Large.robust G b ⊆ seen G b from filter_subset _ _))
  have z : T.2.card ≤ 0 := a.2.2.2.2.2.1
  have low : (T.1.card:ℝ)*b ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) (by positivity)).trans loss
  rw [← (mem_batch.mp hT).2]
  simp only [sites,counts,remnant,Nat.eq_zero_of_le_zero z,zero_mul,Nat.sub_zero]
  refine le_trans (sub_le_sub_left low _) ?_
  rw [sub_le_iff_le_add]
  exact_mod_cast (show n ≤ n - T.1.card*b + T.1.card*b by omega)

set_option maxHeartbeats 1300000 in
theorem high_fund (hs : Witness.LowSetup n b ζ v ε) (hs' : Witness.LowSetup n b ζ 0.75 ε)
    (hu : HighUniform n b d ζ v ε) (hg : G ∉ Distance.exceptional n b)
    (loss : (count b G:ℝ)*b ≤ (n:ℝ)^d)
    (hk : narrow n b k) (hh : (batch G b 0 q).Nonempty) (hp : HighPrepared G b k q ((n:ℝ)^v)) :
    Budget G b k (fun V => (n:ℝ)-(n:ℝ)^d ≤ V.card)
      (2*(ε+4/Witness.charge n)+(ε+ε)) := by
  have hb := hk.1.size
  have hb' : 2 ≤ b := by omega
  have hm : 10000*0*(b+1) ≤ n := by simp
  have hd := dimensions (by simp) hk hh
  let room (V : Block n) := (n:ℝ)-(n:ℝ)^d ≤ V.card
  have large := high_space loss hh
  have hr' (T : Selection n b) (ht : T ∈ batch G b 0 q) : room (left T.1 T.2) := by
    unfold room
    rw [sizes_of_batch ht]
    exact large
  obtain ⟨f,hf,hr,A,p⟩ := high_trials hd hr' hp
  have adm := admissible_of_batch hd hm hk hh hf hr
  obtain ⟨ht,fee⟩ := hu _ _ adm large
  let x := sites n b q
  let θ := theta x b f
  let β := beta x b f
  let H := topPoissonMean x (f (b-1)) (b-1)/2 + (n:ℝ)^ζ
  let gate (i : batch G b 0 q) (σ : (A i).Site) :=
    screen ((A i).blocksAt σ) (A i).V (b-1) θ β H
  have hn := card_pos.mpr hh

  have hx : (n:ℝ) ≤ 2*x := by
    have h : 9499*n ≤ 10000*x := adm.1.1
    exact_mod_cast (show n ≤ 2*x by omega)
  have hx' : x ≤ n := adm.1.2
  refine Budget.of_profiles (R:=2/(batch G b 0 q).card) A (fun i => (p i).weights)
    (fun _ => ((batch G b 0 q).card:ℝ)⁻¹) (fun _ => by positivity) ?_
    hs.geom hs.slot (hs.ready.wide hx hx') (fun i => (p i).shape) (fun i => (p i).profile)
    (fun i => ((p i).data hb').sub) (fun i => (p i).size) (fun i => (p i).volume)
    (fun i l => (p i).same (p l)) (hs.ready.cut hx) gate
    (theta_nn _ _ hb' f) (beta_nn _ _ f) (exp_pos H).le (fun _ _ _ h => h) ?_ ?_
    ?_ ?_
  · rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  · intro i σ
    exact ht.first _ _ _ (((p i).data hb').moved σ.symm)
  · intro i l Ω h1 h2
    exact Trial.shortCost_le (A i) (A l) (p i).size (p l).size Ω
      (ht.sparse _ _ _ _ _ _ ((p i).data hb') ((p l).data hb')
        (Witness.level_room x (b-1)) Ω h1 h2)

  · intro i
    simp_rw [fun j => (p j).residue]
    exact Distance.all_batches hb (by simp) hg q i
  intro i
  refine hs.ready.high_long (p i).shape.size ?_ hn hs'.ready fee (p i).mass
  rw [(p i).volume]
  exact hx

#print axioms high_fund
end Response.Zigzag.Replica.Profile