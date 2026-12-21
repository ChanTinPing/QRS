module

public import ZigzagHighSingleWindow
public import ZigzagHighSparseGraphPhase
@[expose] public section

/-! The sparse high-side second moment of the actual integrated
weights, divided by the product of their actual first moments. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem integratedHighWeight_nonneg {x b k : ℕ} (hb : 0 < b) (P : Finset (Block x)) (T : ℝ) (G : Graph x) :
    0 ≤ integratedHighWeight (b:=b) (k:=k) P T G := by
  unfold integratedHighWeight markMean
  apply sum_nonneg
  intro a _
  have p : 0 < (4:ℝ)*b := by exact_mod_cast (show 0 < 4*b by omega)
  exact mul_nonneg (prod_nonneg fun _ _ => (vertexMarkMass_pos p _).le) (MarkedTerm.weight_nonneg ..)

private theorem highSingleBenchmark_rewrite {x b k f : ℕ} (np : 0 < (ER.pairs x).card) (ε : ℝ) :
    let T := 2*(f:ℝ)/(ER.pairs x).card
    let E := -(f:ℝ)*log 2-T*f/2+((ER.pairs x).card:ℝ)*T^2/8
    exp (E-ε)*(1-topTilt x k b)^k = exp (-ε)*highGraphSingleBenchmark x k b f := by
  intro T E
  unfold highGraphSingleBenchmark
  let N := ((ER.pairs x).card:ℝ)
  have nn : N ≠ 0 := by unfold N; exact_mod_cast np.ne'
  have e : E-ε = -ε+(-(f:ℝ)*log 2)+(-(f:ℝ)^2/(2*N)) := by
    unfold E T N at *
    field_simp
    ring
  rw [e,exp_add,exp_add]
  have e' : exp (-(f:ℝ)*log 2) = (1/2:ℝ)^f := by
    rw [show -(f:ℝ)*log 2 = (f:ℝ)*(-log 2) by ring,exp_natCast_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [e']
  ring

set_option maxHeartbeats 1000000 in
theorem highRelativeSparse_phase {x k b L : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (δhigh : δ < 1) (ep : 0 < ε)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Block (x i))) (f : ℕ),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Block (x i))).PairwiseDisjoint id → (cols : Set (Block (x i))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      (internal rows).card = f → (internal cols).card = f →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      let T := 2*(f:ℝ)/(ER.pairs (x i)).card
      let W (P : Finset (Block (x i))) := integratedHighWeight (b:=b i) (k:=k i) P T
      (∑ σ ∈ Ω, let Q := Slots.rename σ.symm cols
        finiteMean (fun G => W rows G*W Q G)/(finiteMean (W rows)*finiteMean (W Q)))/((x i).factorial:ℝ) ≤ 1+ε := by
  let α := log ((1+ε)/(1+ε/2))/2
  have αp : 0 < α := div_pos (log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))) (by norm_num)
  have eα : exp (2*α)*(1+ε/2) = 1+ε := by
    rw [show 2*α = log ((1+ε)/(1+ε/2)) by unfold α; ring,exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]
  let Θ i := 8*((b i:ℝ)/(x i:ℝ))
  have hΘ : OrderAt x Θ (-1) := by
    simpa only [Θ,zero_sub,zero_add] using
      (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.div (OrderAt.base h.large))
  have pair := highSparseGraphPair_phase h hk phase δhigh (show 0 < ε/2 by positivity) Lroom
  have single := highIntegratedSingle_window h hk hΘ phase αp
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  filter_upwards [peak_geometry h,pair,single,β] with i geo pair single βs rows cols f rcap ccap rd cd rk ck rf cf Ω sparse large
  intro T W
  let V := (univ : Finset (Fin (x i)))
  let Z := highGraphSingleBenchmark (x i) (k i) (b i) f
  have Zp : 0 < Z := by unfold Z highGraphSingleBenchmark; positivity [sub_pos.mpr βs]
  have x2 : 2 ≤ x i := by omega
  have xp : 0 < (x i:ℝ) := by exact_mod_cast geo.1
  have Np : 0 < (ER.pairs (x i)).card := by
    have q := (by positivity : 0 < (x i:ℝ)^2/4).trans_le (pair_count_lower x2)
    exact_mod_cast q
  have fbound := internal_card_bound rd rcap
  rw [rf] at fbound
  have Tcap : |T| ≤ Θ i := by
    rw [abs_of_nonneg (by unfold T; positivity)]
    exact highEdgeTilt_le x2 fbound
  have lower (P : Finset (Block (x i))) (pc : ∀ D ∈ P, D.card ≤ b i)
      (pd : (P : Set (Block (x i))).PairwiseDisjoint id) (pk : (topBlocks P (b i)).card = k i)
      (pf : (internal P).card = f) : exp (-α)*Z ≤ finiteMean (W P) := by
    have e := (single P T pd pc pk Tcap).1
    rw [pf,highSingleBenchmark_rewrite (k:=k i) (b:=b i) Np] at e
    exact e
  have p (σ : Equiv.Perm V) :
      let Q := Slots.rename σ.symm cols
      finiteMean (fun G => W rows G*W Q G)/(finiteMean (W rows)*finiteMean (W Q)) ≤
        exp (2*α)*(highPairGraphAverage (k:=k i) (b:=b i) rows Q T/Z^2) := by
    intro Q
    have Qd := rename_pairwiseDisjoint V cols σ.symm cd
    have Qc (D : Block (x i)) (hD : D ∈ Q) : D.card ≤ b i := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
      rw [card_image_of_injective _ (Slots.move σ.symm).injective]
      exact ccap A hA
    have Qk : (topBlocks Q (b i)).card = k i := by
      unfold Q
      rw [topBlocks_rename,rename_card V _ σ.symm,ck]
    have Qf : (internal Q).card = f := (internal_rename_card cols σ.symm cd).trans cf
    have r := lower rows rcap rd rk rf
    have q := lower Q Qc Qd Qk Qf
    have z : 0 < exp (-α)*Z := mul_pos (exp_pos _) Zp
    have m := mul_le_mul r q z.le (z.trans_le r).le
    have hp : 0 ≤ finiteMean (fun G => W rows G*W Q G) := by
      unfold finiteMean
      exact div_nonneg (sum_nonneg fun G _ => mul_nonneg (integratedHighWeight_nonneg (by omega) _ _ _)
        (integratedHighWeight_nonneg (by omega) _ _ _)) (by positivity)
    refine (div_le_div_of_nonneg_left hp (mul_pos z z) m).trans_eq ?_
    rw [highPairGraphAverage_integrated]
    have e : (exp (-α)*Z)*(exp (-α)*Z) = exp (-(2*α))*Z^2 := by
      rw [show -(2*α) = -α + -α by ring,exp_add]; ring
    rw [e,exp_neg]
    field_simp [(exp_pos (2*α)).ne',Zp.ne']
    rfl
  have r := pair rows cols f rcap ccap rd cd rk ck rf cf Ω sparse large
  change _ ≤ 1+ε
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => p σ)) (by positivity)).trans ?_
  rw [← mul_sum,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left r (exp_pos _).le).trans_eq eα

end Response.Zigzag.Replica.FibreRepair
