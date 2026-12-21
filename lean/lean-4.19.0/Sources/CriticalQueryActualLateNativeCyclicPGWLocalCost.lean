module

public import CriticalQueryTrueResidualForestNativeCorePlantedNumeric0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform site-cost envelope; the polynomial budget here is separate from
the spatial degree-field term. -/
def nativeCyclicPlantedPgwBase (R : ℝ) (T : ℕ) (B J : ℝ) : ℝ :=
  let q := 4/R
  let d := 2*R
  let N := R^2/4
  let u := ((T:ℝ)+q*(T:ℝ)*d)/N
  let b := (T:ℝ)+(T:ℝ)*B
  8*d/N+4*d*(q+u)^2+128*((d*u)^2+(q*b)^2+J^2)

theorem native_cyclic_planted_pgw_base_nonneg {R B J : ℝ} {T : ℕ}
    (hR : 0<R) : 0≤nativeCyclicPlantedPgwBase R T B J := by
  unfold nativeCyclicPlantedPgwBase
  dsimp only
  positivity

omit [Fintype V] in
private theorem forest_planted_good_eager_enlarge
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (cost : List (Arrival (V:=V))→ℝ) (f : V→ℝ) (hf : ∀x,0≤f x)
    (C D A B : ℝ) (hCD : C≤D) (hAB : A≤B) (n : ℕ)
    (w : List (Arrival (V:=V)))
    (h : forestPlantedGoodEager G T S cost f C A n w) :
    forestPlantedGoodEager G T S cost f D B n w := by
  induction n generalizing w with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h1,h2⟩ := h
    exact ⟨h1.trans (add_le_add hCD (mul_le_mul_of_nonneg_right hAB
      (by unfold forestPlantedParentHere; split <;> first | exact hf _ | exact le_rfl))), ih _ h2⟩

set_option maxHeartbeats 4000000 in
theorem native_cyclic_planted_row_cost_0795
    (G : SimpleGraph V) [DecidableRel G.Adj] (K X : Finset V)
    (k T W : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hX : X∈((univ:Finset V)\K).powersetCard k)
    (R D B J μ : ℝ) (hR : 0<R) (hD : 0<D) (hDU:D≤2*R) (hB:0≤B)
    (hμ : 1/64≤μ) (hμ0 : 0≤μ)
    (hDeg : ∀x,R/8≤degreeReal G x∧degreeReal G x≤2*R)
    (hW : ∀ x,(neighbors G x).card≤W+2)
    (hCode : ∀x y,codegreeOff G x y≤B)
    (hReach : (forestPlantedReachSet G (K∪X) K).card≤T)
    (hSeed : K.card≤T)
    (hNum : let H := (((univ:Finset V)\K).card:ℝ)
      let q₀ := (k:ℝ)/H
      let N := R^2/4
      let b := (K.card:ℝ)+(T:ℝ)*B
      let qmin := 1/(3*R)
      (k:ℝ)<N ∧ N+2*R+(T:ℝ)*(2*R)≤H ∧ qmin*H≤(k:ℝ)-(T:ℝ) ∧
      b≤R/16 ∧ 1/64≤(R/8-b)*qmin ∧ q₀≤4/R ∧ |q₀*D-μ|≤J) :
    let F := forestPlantedCursor K k hk
    forestPlantedGoodEager G F (K∪X) (forestPlantedTrueCountCost G F W μ hμ0)
      (fun x=>(degreeReal G x/D-1)^2) (nativeCyclicPlantedPgwBase R T B J) 8192 T [] := by
  classical
  dsimp only at hNum ⊢
  let S := K∪X
  have hS : S∩(univ\K)=X := by
    have hSx : X⊆univ\K := (mem_powersetCard.mp hX).1
    ext v
    by_cases hv : v∈K
    · have hvx : v∉X := fun h=> (mem_sdiff.mp (hSx h)).2 hv
      simp [S,hv,hvx]
    · simp [S,hv]
  have hQ : k=(S∩(univ\K)).card := by rw [hS,(mem_powersetCard.mp hX).2]
  obtain ⟨hKL,hRoom,hQuota,hLoss,hFloor,hq,hm⟩ := hNum
  have hLoss' : (K.card:ℝ)+(T:ℝ)*B≤R/8 := hLoss.trans (by linarith only [hR])
  have hGood := forest_planted_reach_cap_pays_actual_cost G K S subset_union_left k hk hQ
    W T μ (1/64) hμ0 (by norm_num) hμ (T:ℝ) (R/8) (2*R) B (R^2/4) (1/(3*R)) D J
    (Nat.cast_le.mpr hReach) hD (by positivity) hDeg hW hCode (by positivity)
    hKL (by positivity) hRoom hQuota hLoss' hFloor hm
  let q₀ := (k:ℝ)/(((univ:Finset V)\K).card:ℝ)
  let q := 4/R
  let N := R^2/4
  let u₀ := ((T:ℝ)+q₀*(T:ℝ)*(2*R))/N
  let u := ((T:ℝ)+q*(T:ℝ)*(2*R))/N
  let b := (K.card:ℝ)+(T:ℝ)*B
  let b' := (T:ℝ)+(T:ℝ)*B
  let C := 8*(2*R)/N+4*(2*R)*(q₀+u₀)^2+
    (2/(1/64:ℝ))*(((2*R)*u₀)^2+(q₀*b)^2+J^2)
  let A := (2/(1/64:ℝ))*(q₀*D)^2
  have hC : C≤nativeCyclicPlantedPgwBase R T B J := by
    have hq₀ : 0≤q₀ := by unfold q₀; positivity
    have hq' : q₀≤q := hq
    have hu₀ : 0≤u₀ := by unfold u₀; positivity
    have hu : u₀≤u := by
      apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg T))
        (show 0≤2*R by positivity)) _
    have hb : b≤b' := add_le_add_right (Nat.cast_le.mpr hSeed) _
    have hqb : q₀*b≤q*b' := mul_le_mul hq' hb (by unfold b; positivity) (by unfold q; positivity)
    have h1 := pow_le_pow_left₀ (add_nonneg hq₀ hu₀) (add_le_add hq' hu) 2
    have h2 := pow_le_pow_left₀ (show 0≤2*R*u₀ by positivity)
      (mul_le_mul_of_nonneg_left hu (show 0≤2*R by positivity)) 2
    have h3 := pow_le_pow_left₀ (show 0≤q₀*b by unfold b; positivity) hqb 2
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0≤4*(2*R) by positivity)
    unfold C nativeCyclicPlantedPgwBase
    change _≤8*(2*R)/N+4*(2*R)*(q+u)^2+128*((2*R*u)^2+(q*b')^2+J^2)
    rw [show (2:ℝ)/(1/64)=128 by norm_num]
    exact add_le_add (add_le_add le_rfl h4)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) le_rfl) (by norm_num))
  have hA : A≤8192 := by
    have hh := mul_le_mul hq hDU hD.le (show 0≤4/R by positivity)
    have hid : 4/R*(2*R)=8 := by field_simp;ring
    rw [hid] at hh
    have hs := pow_le_pow_left₀ (show 0≤q₀*D by unfold q₀; positivity) hh 2
    unfold A
    linarith only [hs]
  exact forest_planted_good_eager_enlarge G _ S _ _ (fun _=>sq_nonneg _) C _ A _ hC hA T [] hGood

#print axioms native_cyclic_planted_row_cost_0795
end
end JSP960.CriticalQuery.FixedSample

