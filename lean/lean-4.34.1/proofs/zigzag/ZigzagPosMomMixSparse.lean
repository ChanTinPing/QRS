module

public import ZigzagPosMomMixRatio
@[expose] public section

/-! Gated sparse contribution in the simultaneous placement window. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def fBound (x b : ℕ) := 8*((b:ℝ)/(x:ℝ))

theorem fBound_order {x b : ℕ → ℕ} {δ : ℝ} (h : Peak x b (1+δ)) :
    OrderAt x (fun i => fBound (x i) (b i)) (-1) := by
  simpa only [fBound,zero_sub,zero_add] using
    (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.div (OrderAt.base h.large))

set_option maxHeartbeats 1500000 in
theorem mix_sparse {x k b L : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (δhigh : δ < 1) (ep : 0 < ε)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ {r : ℝ}, Choice (x i) (b i) (k i) (fBound (x i) (b i)) r ε →
      ∀ (rows cols : Finset (Block (x i))) (f : ℕ),
      Shape rows (b i) (k i) → Shape cols (b i) (k i) →
      (internal rows).card = f → (internal cols).card = f →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      let T := 2*(f:ℝ)/(ER.pairs (x i)).card
      (∑ σ ∈ Ω, cutPair (b i) (k i) rows (Slots.rename σ.symm cols) T r /
        (highGraphSingleBenchmark (x i) (k i) (b i) f)^2)/((x i).factorial:ℝ) ≤
          (tail (x i) (b i) r+2*ε)*(exp ε*(1+ε)) := by
  obtain ⟨ζ,J,K,zp,ζlow,ζhigh,zhalf,hJ,hK,Jroom⟩ := highSparseCutoffs h hk phase δhigh
  obtain ⟨η,ηp,placements⟩ := highSparsePlacement_charge_window h hk hJ hK phase δhigh zp ζlow ζhigh zhalf
    ep (show (0:ℝ) ≤ 8 by norm_num) Jroom Lroom
  let Θ i := 8*((b i:ℝ)/(x i:ℝ))
  have geo := highSparse_edgeCharge_window h hJ hK (by linarith) (by linarith) ηp
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  filter_upwards [peak_geometry h,Jroom,placements,geo,β] with
    i geom jr pl ge βs r choice rows cols f p q rf cf Ω sparse large
  have sp := p
  obtain ⟨rdis,rcap,rk⟩ := p
  obtain ⟨cdis,ccap,ck⟩ := q
  have hb : 3 ≤ b i := by omega
  have tn : 0 ≤ tail (x i) (b i) r := by
    rw [← plain_ev _ hb]
    exact (law_tail_bounds ..).1
  have pos : 0 ≤ tail (x i) (b i) r+2*ε := by positivity
  intro T
  let V : Finset (Fin (x i)) := univ
  let g (σ : Equiv.Perm V) :=
    cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ)
  let cost (σ : Equiv.Perm V) := T*g σ
  let F (σ : Equiv.Perm V) := highPlacementWeight V rows cols (k i) (b i) σ
  let e := placementEdgeExponent V rows cols
  let Z := highGraphSingleBenchmark (x i) (k i) (b i) f
  have fbound := internal_card_bound rdis rcap
  rw [rf] at fbound
  have xp : (0:ℝ) < x i := by exact_mod_cast geom.1
  have hp : 2 ≤ x i := by omega
  have np : 0 < (ER.pairs (x i)).card := by
    have n := (by positivity : 0 < (x i:ℝ)^2/4).trans_le (pair_count_lower hp)
    exact_mod_cast n
  have Tcap : |T| ≤ Θ i := by
    rw [abs_of_nonneg (by unfold T; positivity)]
    exact highEdgeTilt_le hp fbound
  have charge := pl rows cols rcap ccap rdis cdis rk ck Ω cost sparse large
    (fun σ _ => (ge rows cols f σ rdis cdis rcap ccap rf).1) (fun σ _ hj hK' =>
      (ge rows cols f σ rdis cdis rcap ccap rf).2 (Nat.cast_le.mp (hj.trans jr)) hK')
  have ebound := placementEdgeExponent_le_forced hp rows cols rdis cdis rf cf
  have point (σ : Equiv.Perm V) :
      cutPair (b i) (k i) rows (Slots.rename σ.symm cols) T r/Z^2 ≤
        (tail (x i) (b i) r+2*ε)*(exp ε*(exp (-e)*(exp (cost σ)*F σ))) := by
    let Q := Slots.rename σ.symm cols
    have Qd := rename_pairwiseDisjoint V cols σ.symm cdis
    have Qc (D : Block (x i)) (hD : D ∈ Q) : D.card ≤ b i := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
      rw [card_image_of_injective _ (Slots.move σ.symm).injective]
      exact ccap A hA
    have Qf : (internal Q).card = f := (internal_rename_card cols σ.symm cdis).trans cf
    have Qk : (topBlocks Q (b i)).card = k i := by
      unfold Q
      rw [topBlocks_rename,rename_card V _ σ.symm,ck]
    have qr := mix_ratio hb rows Q rf Qf np ep choice sp ⟨Qd,Qc,Qk⟩ Tcap
    refine qr.trans (mul_le_mul_of_nonneg_left ?_ pos)
    have E : (internal rows ∩ internal Q).card = g σ :=
      placement_common_edges V rows cols (fun D _ => subset_univ D) rdis cdis σ
    rw [E,topBlocks_rename]
    have nn : 0 ≤ highPairMarkRatio (topBlocks rows (b i) ∪ Slots.rename σ.symm (topBlocks cols (b i))) (k i) (b i) := by
      unfold highPairMarkRatio highMarkedMass
      exact div_nonneg (highMarkMean_exp_pos (by omega) _).le (pow_pos (sub_pos.mpr βs) _).le
    unfold F highPlacementWeight
    calc
      _ ≤ (2:ℝ)^(g σ)*exp (-e+cost σ+ε)*
          highPairMarkRatio (topBlocks rows (b i) ∪ Slots.rename σ.symm (topBlocks cols (b i))) (k i) (b i) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) nn
        change -(f:ℝ)^2/(ER.pairs (x i)).card+T*g σ+ε ≤ -e+T*g σ+ε
        have ee : e ≤ (f:ℝ)^2/(ER.pairs (x i)).card := ebound
        rw [neg_div]
        exact add_le_add_left (add_le_add_left (neg_le_neg ee) _) _
      _ = _ := by rw [exp_add,exp_add]; ring
  have e₁ := div_le_div_of_nonneg_right (sum_le_sum (s:=Ω) (fun σ _ => point σ)) (show 0 ≤ ((x i).factorial:ℝ) by positivity)
  refine e₁.trans ?_
  rw [← mul_sum,mul_div_assoc (tail (x i) (b i) r+2*ε),← mul_sum,mul_div_assoc (exp ε),← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left charge (exp_pos _).le) pos

#print axioms mix_sparse
end CountGate

end Response.Zigzag.Replica.FibreRepair
