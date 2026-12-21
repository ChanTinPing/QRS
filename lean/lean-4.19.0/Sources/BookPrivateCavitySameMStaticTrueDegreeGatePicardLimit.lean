module

public import BookPrivateCavitySameMStaticTrueDegreeGatePicardDepth
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.degGateDepth (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞) (n : ℕ)
    (e : E) (q : T) (t : ℝ) : ℝ :=
  (C.gatedRegularHit (degreeGateFixedTypeClock τ a) n e q t).toReal

theorem degree_gate_depth_cont (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] (n : ℕ) (e : E) (q : T) : Continuous (C.degGateDepth τ a n e q) := by
  unfold Catalog.degGateDepth
  simp_rw [degree_gate_regular_hit_toReal_integral C _ n e q _
    (fun g=>degree_gate_regular_mass_continuous C τ a n g (some q))]
  have hF : Continuous (fun x=>
    (C.gatedMass (degreeGateFixedTypeClock τ a) n (C.left e q) (some q) x).toReal*
    (C.gatedMass (degreeGateFixedTypeClock τ a) n (C.right e q) (some q) x).toReal) :=
    (degree_gate_regular_mass_continuous C τ a n _ _).mul (degree_gate_regular_mass_continuous C τ a n _ _)
  exact (continuous_primitive (fun _ _=>hF.intervalIntegrable _ _) 0).comp
    (continuous_subtype_val.comp continuous_clipTime)

theorem degree_gate_depth_bounds (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] (n : ℕ) (e : E) (q : T) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    0≤C.degGateDepth τ a n e q t ∧ C.degGateDepth τ a n e q t≤t :=
  degree_gate_regular_hit_time_upper C _ n e q t ht

theorem degree_gate_weighted_cont (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    (f : E→T→ℝ→ℝ) (hf : ∀ e q,Continuous (f e q)) (e : E) (q : T) :
    Continuous (C.degreeGateWeighted τ a f e q) :=
  continuous_const.mul ((continuous_omit C f hf _ _).mul (continuous_omit C f hf _ _))

theorem degree_gate_depth_step (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] (n : ℕ) (e : E) (q : T) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    C.degGateDepth τ a (n+1) e q t =
      ∫ x in (0:ℝ)..t,C.degreeGateWeighted τ a (C.degGateDepth τ a n) e q x :=
  degree_gate_actual_regular_successor C τ a n e q t ht

theorem degree_gate_successive_limit_error (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B) (n : ℕ) :
    ∀ e q t,t∈Set.Icc 0 1 →
      |C.degGateDepth τ a (n+1) e q t-C.degGateDepth τ a n e q t| ≤
        (2*B)^n*t^(n+1)/(Nat.factorial (n+1):ℝ) := by
  induction n with
  | zero =>
    intro e q t ht
    have h0 := degree_gate_depth_bounds C τ a 0 e q t ht
    have h1 := degree_gate_depth_bounds C τ a 1 e q t ht
    simpa using (abs_le.mpr ⟨by linarith,by linarith⟩ :
      |C.degGateDepth τ a 1 e q t-C.degGateDepth τ a 0 e q t| ≤ t)
  | succ n ih =>
    intro e q t ht
    let D (x : ℝ) : ℝ := (2*B)^n*x^(n+1)/(Nat.factorial (n+1):ℝ)
    let F := C.degreeGateWeighted τ a (C.degGateDepth τ a (n+1)) e q
    let G := C.degreeGateWeighted τ a (C.degGateDepth τ a n) e q
    have hF : Continuous F := degree_gate_weighted_cont C τ a _ (degree_gate_depth_cont C τ a (n+1)) e q
    have hG : Continuous G := degree_gate_weighted_cont C τ a _ (degree_gate_depth_cont C τ a n) e q
    have hD : Continuous D := by unfold D; fun_prop
    rw [degree_gate_depth_step C τ a (n+1) e q t ht,degree_gate_depth_step C τ a n e q t ht,
      ←intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ x in (0:ℝ)..t,|F x-G x| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (f:=fun x=>F x-G x) ht.1)
      _ ≤ ∫ x in (0:ℝ)..t,2*B*D x := by
        apply integral_mono_on ht.1
          ((hF.sub hG).abs.intervalIntegrable _ _) ((continuous_const.mul hD).intervalIntegrable _ _)
        intro x hx
        have hxt : x∈Set.Icc 0 1 := ⟨hx.1,hx.2.trans ht.2⟩
        have hb (m : ℕ) (y : E) (z : T) : 0≤C.degGateDepth τ a m y z x ∧ C.degGateDepth τ a m y z x≤1 := by
          have H := degree_gate_depth_bounds C τ a m y z x hxt
          exact ⟨H.1,H.2.trans hxt.2⟩
        exact degree_gate_weighted_lipschitz C τ a _ _ x B (D x) (by have hx0 := hxt.1; dsimp [D]; positivity)
          hB (hb (n+1)) (hb n) (fun y z=>ih y z x hxt) e q
      _ = _ := by
        calc
          _ = ∫ x in (0:ℝ)..t, ((2*B)^(n+1)/(Nat.factorial (n+1):ℝ))*x^(n+1) := by
            apply integral_congr
            intro x _
            unfold D
            rw [pow_succ]
            ring
          _ = _ := by
            rw [intervalIntegral.integral_const_mul,integral_nat_monomial,Nat.factorial_succ (n+1),Nat.cast_mul]
            push_cast
            have hn : (n:ℝ)+1+1≠0 := by positivity
            have hf : (Nat.factorial (n+1):ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos (n+1)).ne'
            field_simp [hn,hf]
            exact Or.inl (mul_comm _ _)

variable [Fintype E] [Fintype T]

def Catalog.degreeGateDepthMap (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) : C(ClockWindow,(E×T)→ℝ) :=
  ⟨fun t j=>C.degGateDepth τ a n j.1 j.2 t,
    continuous_pi fun j=>(degree_gate_depth_cont C τ a n j.1 j.2).comp continuous_subtype_val⟩

theorem degree_gate_depth_map_dist (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B) (n : ℕ) :
    dist (C.degreeGateDepthMap τ a n) (C.degreeGateDepthMap τ a (n+1)) ≤
      (2*B)^n/(Nat.factorial (n+1):ℝ) := by
  let D := (2*B)^n/(Nat.factorial (n+1):ℝ)
  have hD : 0≤D := by dsimp [D]; positivity
  rw [dist_comm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ hD).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  change |C.degGateDepth τ a (n+1) i.1 i.2 x-C.degGateDepth τ a n i.1 i.2 x|≤D
  refine (degree_gate_successive_limit_error C τ a hB₀ hB n i.1 i.2 x x.2).trans ?_
  have hx : (x:ℝ)^(n+1)≤1 := pow_le_one₀ x.2.1 x.2.2
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hx) (Nat.cast_nonneg _)

theorem degree_gate_depth_map_limit (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B) :
    ∃ M : C(ClockWindow,(E×T)→ℝ),Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _
    (degree_gate_depth_map_dist C τ a hB₀ hB) (summable_depthBound hB₀))
end
end JSP960.BookPrivateCavity
