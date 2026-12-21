module

public import ZigzagLowSameResidue
public import ZigzagLowTruncationWindow
@[expose] public section

/-! The same-residue case of VII (3), normalized by the actual
first moments of the two lower product-graph terms. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

set_option maxHeartbeats 1300000 in
theorem lowSamePairWindow {x k b : ℕ → ℕ} {a ε : ℝ} (h : Peak x b a)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (ha : 3/2 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P Q : Finset (Block (x i))) (f : ℕ),
      (P : Set (Block (x i))).PairwiseDisjoint id → (Q : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (∀ D ∈ Q, D.card ≤ b i) →
      (internal P).card = f → (internal Q).card = f →
      (topBlocks P (b i)).card = k i → (topBlocks Q (b i)).card = k i →
      let β := topTilt (x i) (k i) (b i)
      let S := topPoissonMean (x i) (k i) (b i)
      let N := ((ER.pairs (x i)).card:ℝ)
      let g := (internal P ∩ internal Q).card
      let j := (topBlocks P (b i) ∩ topBlocks Q (b i)).card
      let W (P : Finset (Block (x i))) (G : Graph (x i)) :=
        (lowMarkedTerm (b:=b i) (k:=k i) P 1).weight (fun U => inside U.val) G
      finiteMean (fun G => W P G*W Q G)/(finiteMean (W P)*finiteMean (W Q)) ≤
        (2:ℝ)^g*exp (-(f:ℝ)^2/N-S+(2*(f:ℝ)/N)*g+2*β*j+ε) := by
  let η := ε/5
  have ηp : 0 < η := by unfold η; positivity
  let β i := topTilt (x i) (k i) (b i)
  let Γ i := 2*β i
  let F i := 32*((b i:ℝ)^2/(x i:ℝ))
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by
    simpa only [β,topTilt,show 2-a-1 = 1-a by ring] using hS.div hk
  have hΓ : OrderAt x Γ (1-a) := by simpa only [Γ,zero_add] using (W 2 (by norm_num)).mul hβ
  have hF : OrderAt x F (-1) := by
    simpa only [F,mul_zero,zero_sub,zero_add] using (W 32 (by norm_num)).mul ((h.small.nat 2).div X)
  have env := taggedEnvelope_formula_window h hΓ hF (by linarith) (by linarith) (by linarith)
    (by linarith) (show (0:ℝ)<2 by norm_num) ηp
  filter_upwards [peak_geometry h,hk.pos,hβ.pos,env,
    lowSingleGraphMass_window h hk ha (show (0:ℝ)<1 by norm_num) ηp,
    lowSingleWindow h hk ha (show (0:ℝ)<2 by norm_num) ηp] with i geo kp βp env one two P Q f pd qd pc qc pf qf pk qk
  intro beta S N g j Weight
  obtain ⟨xp,hb,hlt,_,_,_⟩ := geo
  have kp' : 0 < k i := by exact_mod_cast kp
  have kx := (Nat.le_mul_of_pos_left _ (by omega : 0 < b i)).trans
    (highMark_partition_size (fun _ hD _ hE ne => pd (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne) pk
      (fun _ hD => (mem_filter.mp hD).2))
  let R := internal P ∪ internal Q
  let θ := lowSingleField (x i) (k i) (b i) f 2
  let γ := Γ i
  let G := taggedGraphMass R (fun _ => θ) univ (fun _ : Label (x i) (b i) => γ)
  let L := taggedEffectiveExponent R (fun _ => θ) (fun _ : Label (x i) (b i) => γ)
  let T := 2*(f:ℝ)/N
  let A := -(f:ℝ)*log 2
  let B := (f:ℝ)^2/N
  have hb' : 2 ≤ b i := by omega
  have θb : |θ| ≤ F i := by
    have fbd := internal_card_bound pd pc
    rw [pf] at fbd
    simpa only [F,θ,show (16:ℝ)*2=32 by norm_num] using lowSingleField_le (by omega : 2 ≤ x i)
      (by omega : 1 ≤ b i) fbd kx (show (0:ℝ)<2 by norm_num)
  have γn : 0 ≤ γ := by unfold γ Γ; positivity
  have γb : 1-exp (-γ) ≤ Γ i := by
    have e := add_one_le_exp (-γ)
    change _ ≤ γ
    linarith
  obtain ⟨legal,size,degree⟩ := twoPlacements_forcing_bounds pd qd pc qc
  have e := env R legal size (2*b i) (by push_cast; rfl) degree (fun _ => θ) (fun _ => γ)
    (fun _ _ => θb) (fun _ => ⟨γn,γb⟩)
  have envb : G ≤ exp (L+η) := e.2.trans ((log_le_iff_le_exp (taggedEnvelope_positive R _ _)).mp
    (by have e := (abs_le.mp e.1).2; linarith only [e]))
  let L₁ := taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label (x i) (b i) => γ)
  have compare := lowSamePair_compare P Q hb' hlt.le kp' pd qd pc qc pf qf pk qk
  change L ≤ L₁-((f:ℝ)-g)*log 2-2*B+T*g-2*beta*((k i:ℝ)-j)+(f:ℝ)*|lowSingleContact (x i) (k i) (b i) 2| at compare
  have contact := (two P pd pc pk).2.2
  rw [pf] at contact
  have e₂ := (abs_le.mp (two P pd pc pk).2.1).2
  rw [pf] at e₂
  change L₁+γ*expected (x i) (b i)-lowSingleLeading (x i) (k i) (b i) f 2 ≤ η at e₂
  have lead_two : lowSingleLeading (x i) (k i) (b i) f 2 = A := by
    unfold lowSingleLeading A
    norm_num
  rw [lead_two] at e₂
  have Sβ : S = beta*k i := by
    unfold S beta topTilt
    rw [div_mul_cancel₀ _ (by exact_mod_cast kp'.ne')]
  have pair_bound : finiteMean (fun G => Weight P G*Weight Q G) ≤
      exp (2*A+(g:ℝ)*log 2-2*B-2*S+T*g+2*beta*j+3*η) := by
    unfold Weight
    rw [lowSamePairMean P Q (pf.trans qf.symm),pf]
    have e := mul_le_mul_of_nonneg_left envb (exp_pos (γ*expected (x i) (b i))).le
    rw [← exp_add] at e
    refine e.trans (exp_le_exp.mpr ?_)
    unfold A
    rw [Sβ]
    nlinarith only [compare,e₂,contact]
  have lead_one : lowSingleLeading (x i) (k i) (b i) f 1 = A-(B+S)/2 := by
    unfold lowSingleLeading A B
    change -(f:ℝ)*log 2+((1:ℝ)^2/2-1)*((f:ℝ)^2/N+S) = _
    ring
  have term (D : Finset (Block (x i))) (dd : (D : Set (Block (x i))).PairwiseDisjoint id)
      (dc : ∀ E ∈ D, E.card ≤ b i) (df : (internal D).card = f) (dk : (topBlocks D (b i)).card = k i) :
        exp (A-(B+S)/2-η) ≤ finiteMean (Weight D) := by
    unfold Weight
    rw [lowMarkedTerm_mean,← exp_log (lowSingleGraphMass_pos D 1)]
    apply exp_le_exp.mpr
    have u := (abs_le.mp (one D dd dc dk)).1
    rw [df,lead_one] at u
    linarith only [u]
  have p := term P pd pc pf pk
  have q := term Q qd qc qf qk
  have qq := (exp_pos _).trans_le q
  have nonneg : 0 ≤ finiteMean (fun G => Weight P G*Weight Q G) :=
    div_nonneg (sum_nonneg fun G _ => mul_nonneg (MarkedTerm.weight_nonneg ..) (MarkedTerm.weight_nonneg ..)) (by positivity)
  have d := mul_le_mul p q (exp_pos _).le ((exp_pos _).trans_le p).le
  rw [← exp_add] at d
  have dpos := exp_pos ((A-(B+S)/2-η)+(A-(B+S)/2-η))
  refine ((div_le_div_of_nonneg_left nonneg dpos d).trans (div_le_div_of_nonneg_right pair_bound dpos.le)).trans_eq ?_
  rw [← exp_sub,show (2:ℝ)^g = exp ((g:ℝ)*log 2) by rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)],← exp_add]
  congr 1
  unfold T B η
  ring

end Response.Zigzag.Replica.FibreRepair
