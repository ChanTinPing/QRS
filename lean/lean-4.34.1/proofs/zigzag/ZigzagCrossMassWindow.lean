module

public import ZigzagDoubleMass
@[expose] public section

/-! VII (3) for the product graph. Uniform over two placements in
distinct residues of a common size, with the shared top classes retained. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

set_option maxHeartbeats 950000 in
theorem cross_mass_window {n x k b : ℕ → ℕ} {a d p ε : ℝ}
    (h : Peak n b a) (g : Peak x b d) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ht : OrderAt n (fun i => topTilt (x i) (k i) (b i)) p)
    (ha : 6/5 < a) (hd : 1 < d) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P Q : Finset (Block (n i))) (V V' : Block (n i)) (f : ℕ),
      V.card = x i → V'.card = x i →
      (∀ U ∈ P, U ⊆ V) → (∀ U ∈ Q, U ⊆ V') →
      (P : Set (Block (n i))).PairwiseDisjoint id → (Q : Set (Block (n i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (∀ D ∈ Q, D.card ≤ b i) →
      (internal P).card = f → (internal Q).card = f →
      (f:ℝ) ≤ (x i:ℝ)*b i → k i ≤ x i →
      let β := topTilt (x i) (k i) (b i)
      let θ := lowSingleField (x i) (k i) (b i) f 1
      let T := (f:ℝ)/(ER.pairs (x i)).card
      doubleMass P Q V V' (b i) θ β ≤
        singleMass P V (b i) θ β * singleMass Q V' (b i) θ β *
          exp (leadingInteraction P Q V V' (b i) β T + ε) := by
  let Z i := 2*topTilt (x i) (k i) (b i)
  let H i := 32*((b i:ℝ)^2/(x i:ℝ))
  have hz : OrderAt n Z p := by
    simpa only [Z,zero_add] using (OrderAt.fixed h.large (show (0:ℝ)<2 by norm_num)).mul ht
  have hh : OrderAt n H (-1) := by
    simpa only [H,mul_zero,zero_sub,zero_add] using
      (OrderAt.fixed h.large (show (0:ℝ)<32 by norm_num)).mul ((h.small.nat 2).div hx)
  have ee : 0 < ε/4 := by positivity
  filter_upwards [single_mass_window h hz hh ha pneg phase close triple ee,
    double_mass_window h hz hh pneg phase close triple ee,
    cross_remainder_window g hk hd ee, peak_geometry g, hk.pos, ht.pos] with
    i single pair rem geo kp bp P Q V V' f hv hv' p₁ p₂ pd qd pc qc pf qf hf kx
  intro β θ T
  obtain ⟨_,hb,hlt,_,_,_⟩ := geo
  have h₂ : 2 ≤ b i := by omega
  have hθ : 2*|θ| ≤ H i := by
    unfold H
    linarith only [lowSingleField_le (by omega : 2 ≤ x i) (by omega : 1 ≤ b i) hf kx
      (show (0:ℝ)<1 by norm_num)]
  have hz' : 2*β ≤ Z i := le_rfl
  have e₁ := single P V θ β pd pc hθ bp.le hz'
  have e₂ := single Q V' θ β qd qc hθ bp.le hz'
  have e₃ := pair P Q V V' θ β pd qd pc qc hθ bp.le hz'
  have e₄ := cross_relative p₁ p₂ pd qd pc qc (hv.trans hv'.symm) h₂ θ β
  have e₅ := interaction_upper (V:=V) h₂ (by omega) (show 0 < k i by exact_mod_cast kp) pf qf V'
  dsimp only at e₄ e₅
  rw [hv] at e₄ e₅
  have A : 0 < singleMass P V (b i) θ β := graphMass_pos _ _ _
  have B : 0 < singleMass Q V' (b i) θ β := graphMass_pos _ _ _
  have C : 0 < doubleMass P Q V V' (b i) θ β := graphMass_pos _ _ _
  rw [← log_le_log_iff C (by positivity),log_mul (mul_pos A B).ne' (exp_pos _).ne',
    log_mul A.ne' B.ne',log_exp]
  linarith only [e₁,e₂,e₃,e₄,e₅,rem f hf]

#print axioms cross_mass_window
end Response.Zigzag.Replica.FibreRepair
