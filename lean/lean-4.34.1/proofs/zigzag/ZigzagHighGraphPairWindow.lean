module

public import ZigzagHighEdgeRemainder
public import ZigzagHighSparsePlacementWindow
@[expose] public section

/-! The actual two-mark graph moment is at most the local mark
envelope, with uniform asymptotic error. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def highPairGraphMass {x b k : ℕ} (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) : ℝ :=
  let z₁ := highLabelProb b (topTilt x k b) a true
  let z₂ := highLabelProb b (topTilt x k b) a false
  let γ₁ := highLabelPenalty b (topTilt x k b) a true
  let γ₂ := highLabelPenalty b (topTilt x k b) a false
  exp (fairIntensity z₁+fairIntensity z₂)*
    taggedGraphMass (internal P ∪ internal Q) (fun e => highSideField T z₁ e+highSideField T z₂ e)
      univ (fun U => γ₁ U+γ₂ U)

theorem taggedEnvelope_positive {x b : ℕ} (R : ER.Edges x) (Θ : EdgeField x) (γ : Label x b → ℝ) :
    0 < taggedEnvelopeMass R Θ γ := by
  let G : Graph x := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  unfold taggedEnvelopeMass taggedGraphMass
  have h : 0 < ∑ H : Graph x, fieldTerm R Θ H*tagPenalty (univ.filter (retained R)) (fun s => inside s.val) γ H := by
    have g : 0 < fieldTerm R Θ G*tagPenalty (univ.filter (retained R)) (fun s => inside s.val) γ G := by
      unfold G fieldTerm Zigzag.miss tagPenalty
      simp only [disjoint_empty_left,ite_true,one_mul]
      positivity
    exact g.trans_le (single_le_sum (f:=fun H : Graph x => fieldTerm R Θ H*
      tagPenalty (univ.filter (retained R)) (fun s => inside s.val) γ H)
      (fun H _ => by unfold fieldTerm Zigzag.miss tagPenalty; positivity) (mem_univ G))
  exact mul_pos (exp_pos _) (div_pos (mul_pos (exp_pos _) h) (by positivity))

set_option maxHeartbeats 1100000 in
theorem highPairGraphMass_window {x k b : ℕ → ℕ} {δ ε : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) {Θ : ℕ → ℝ} (hΘ : OrderAt x Θ (-1))
    (δp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P Q : Finset (Block (x i))) (T : ℝ) (a : Fin (x i) → Bool × Bool),
      (P : Set (Block (x i))).PairwiseDisjoint id → (Q : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (∀ D ∈ Q, D.card ≤ b i) → |T| ≤ Θ i →
      let R := internal P ∪ internal Q
      highPairGraphMass (k:=k i) (b:=b i) P Q T a ≤
        exp (-(R.card:ℝ)*log 2-T*R.card+((ER.pairs (x i)).card:ℝ)*T^2/2+
          highMarkedExponent (topBlocks P (b i) ∪ topBlocks Q (b i)) (k i) (b i) a + ε) := by
  let β i := topTilt (x i) (k i) (b i)
  let z i := β i*(1+4*(b i:ℝ)^2)
  let U i := 2*z i
  let edge i := 2*expected (x i) (b i)*z i*((b i:ℝ)^2/(x i:ℝ)^2)
  let cross i := 2*expected (x i) (b i)*(z i)^2*((b i:ℝ)^2/(x i:ℝ)^2)
  let η i := 2*Θ i+4*edge i
  let X := OrderAt.base h.large
  let K (r : ℝ) (p : 0 < r) := OrderAt.fixed h.large p
  have hβ := topTilt_order h hk
  have hz : OrderAt x z (-δ) := by
    have e := hβ.mul ((K 1 zero_lt_one).add ((K 4 (by norm_num)).mul (h.small.nat 2)) h.large)
    simpa only [z,β,mul_zero,zero_add,max_self,add_zero] using e
  have hU : OrderAt x U (-δ) := by simpa only [U,zero_add] using (K 2 (by norm_num)).mul hz
  have hE : OrderAt x edge (-1) := by
    have e := (((K 2 (by norm_num)).mul h.amount).mul hz).mul ((h.small.nat 2).div (X.nat 2))
    convert e using 1
    norm_num
  have hC : OrderAt x cross (-1-δ) := by
    have e := (((K 2 (by norm_num)).mul h.amount).mul (hz.nat 2)).mul ((h.small.nat 2).div (X.nat 2))
    convert e using 1
    norm_num
    ring
  have hη : OrderAt x η (-1) := by
    simpa only [η,zero_add,max_self] using (((K 2 (by norm_num)).mul hΘ).add ((K 4 (by norm_num)).mul hE) h.large)
  have zs := hz.smaller (K (1/2) (by norm_num)) h.large (by linarith)
  have p : 0 < ε/2 := by positivity
  have envelope := taggedEnvelope_formula_window h hU hη (by linarith) (by linarith) (by linarith)
    (by linarith) (show (0:ℝ)<2 by norm_num) p
  filter_upwards [peak_geometry h,zs,hz.pos,envelope,highEdgeRemainder_window h hC hΘ δp p] with
    i geom small zp env rem P Q T a pd qd pc qc Tcap
  let R := internal P ∪ internal Q
  let z₁ := highLabelProb (b i) (β i) a true
  let z₂ := highLabelProb (b i) (β i) a false
  let γ₁ := highLabelPenalty (b i) (β i) a true
  let γ₂ := highLabelPenalty (b i) (β i) a false
  let zc := overlapLabelProb z₁ z₂
  let θ (e : Fin (x i) × Fin (x i)) := highSideField T z₁ e+highSideField T z₂ e
  let γ (U : Label (x i) (b i)) := γ₁ U+γ₂ U
  let E := taggedEffectiveExponent R θ γ
  let V := -(R.card:ℝ)*log 2-T*R.card+((ER.pairs (x i)).card:ℝ)*T^2/2+
    highMarkedExponent (topBlocks P (b i) ∪ topBlocks Q (b i)) (k i) (b i) a
  obtain ⟨xp,hb,hlt,_,_,_⟩ := geom
  obtain ⟨legal,rs,degree⟩ := twoPlacements_forcing_bounds pd qd pc qc
  have bb : 0 ≤ β i := by unfold β topTilt topPoissonMean; positivity
  have tag (s : Bool) (U : Label (x i) (b i)) :
      0 ≤ highLabelProb (b i) (β i) a s U ∧ highLabelProb (b i) (β i) a s U ≤ z i := by
    have e := highTagProb_bounds bb (by omega) (mem_powersetCard.mp U.property).2 a s
    exact ⟨(by positivity : 0 ≤ (3/4:ℝ)*β i).trans e.1,e.2⟩
  have tagG (D : Label (x i) (b i)) : 0 ≤ γ D ∧ 1-exp (-γ D) ≤ U i := by
    let x₁ := z₁ D
    let x₂ := z₂ D
    have h₁ := tag true D
    have h₂ := tag false D
    change 0 ≤ x₁ ∧ x₁ ≤ z i at h₁
    change 0 ≤ x₂ ∧ x₂ ≤ z i at h₂
    have p₁ : 0 < 1-x₁ := by linarith
    have p₂ : 0 < 1-x₂ := by linarith
    have g₁ := log_nonpos p₁.le (show 1-x₁ ≤ 1 by linarith)
    have g₂ := log_nonpos p₂.le (show 1-x₂ ≤ 1 by linarith)
    change 0 ≤ -log (1-x₁)+ -log (1-x₂) ∧ 1-exp (-(-log (1-x₁)+ -log (1-x₂))) ≤ 2*z i
    refine ⟨by linarith,?_⟩
    rw [show -(-log (1-x₁)+ -log (1-x₂)) = log (1-x₁)+log (1-x₂) by ring,
      exp_add,exp_log p₁,exp_log p₂]
    nlinarith only [h₁.2,h₂.2,mul_nonneg h₁.1 h₂.1]
  have xR : 0 < (x i:ℝ) := by exact_mod_cast xp
  have x1 : (2:ℝ) ≤ x i := by exact_mod_cast (show 2 ≤ x i by omega)
  have frac : (b i:ℝ)*((b i:ℝ)-1)/((x i:ℝ)*((x i:ℝ)-1)) ≤ 2*(b i:ℝ)^2/(x i:ℝ)^2 := by
    have d : 0 < (x i:ℝ)*((x i:ℝ)-1) := mul_pos xR (by linarith)
    apply (div_le_div_iff₀ d (sq_pos_of_pos xR)).mpr
    have m := mul_nonneg (show 0 ≤ (x i:ℝ)-2 by linarith) (mul_nonneg (sq_nonneg (b i:ℝ)) xR.le)
    have m' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b i)) (sq_nonneg (x i:ℝ))
    nlinarith only [m,m']
  have J (s : Bool) (e : Fin (x i) × Fin (x i)) (he : e ∈ ER.pairs (x i)) :
      |fairEdgeIntensity (highLabelProb (b i) (β i) a s) e| ≤ edge i := by
    refine (fairEdgeIntensity_bound _ (Z:=z i) (fun U => ?_) he (by omega) hlt.le).trans ?_
    · rw [abs_of_nonneg (tag s U).1]
      exact (tag s U).2
    exact (mul_le_mul_of_nonneg_left frac (mul_nonneg zp.le (by unfold expected; positivity))).trans_eq
      (by unfold edge; ring)
  have jc (e : Fin (x i) × Fin (x i)) (he : e ∈ ER.pairs (x i)) :
      |fairEdgeIntensity zc e| ≤ cross i := by
    refine (fairEdgeIntensity_bound zc (Z:=(z i)^2) (fun U => ?_) he (by omega) hlt.le).trans ?_
    · unfold zc overlapLabelProb
      rw [abs_mul,abs_of_nonneg (tag true U).1,abs_of_nonneg (tag false U).1,pow_two]
      exact mul_le_mul (tag true U).2 (tag false U).2 (tag false U).1 zp.le
    exact (mul_le_mul_of_nonneg_left frac (by unfold expected; positivity :
      0 ≤ (z i)^2*expected (x i) (b i))).trans_eq (by unfold cross; ring)
  have field (e : Fin (x i) × Fin (x i)) (he : e ∈ ER.pairs (x i)) : |θ e| ≤ η i := by
    have H (s : Bool) : |highSideField T (highLabelProb (b i) (β i) a s) e| ≤ Θ i+2*edge i := by
      unfold highSideField
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add Tcap (mul_le_mul_of_nonneg_left (J s e he) (by norm_num))
    unfold θ η
    exact ((abs_add_le ..).trans (add_le_add (H true) (H false))).trans_eq (by ring)
  have Eeq : E+fairIntensity z₁+fairIntensity z₂ = V+highEdgeRemainder R T zc :=
    highTaggedEffectiveExponent_pair P Q (k i) a pd qd pc qc (by omega) small.le T
  have out := env R legal rs (2*b i) (by push_cast; rfl) degree θ γ field tagG
  have remE := rem R T zc legal rs Tcap jc
  have u : log (taggedEnvelopeMass R θ γ) ≤ E+ε/2 :=
    sub_le_iff_le_add'.mp ((le_abs_self _).trans out.1)
  have b' : taggedEnvelopeMass R θ γ ≤ exp (E+ε/2) := (log_le_iff_le_exp (taggedEnvelope_positive _ _ _)).mp u
  change exp (fairIntensity z₁+fairIntensity z₂)*taggedGraphMass R θ univ γ ≤ exp (V+ε)
  refine (mul_le_mul_of_nonneg_left (out.2.trans b') (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [Eeq,(le_abs_self _).trans remE])

end Response.Zigzag.Replica.FibreRepair
