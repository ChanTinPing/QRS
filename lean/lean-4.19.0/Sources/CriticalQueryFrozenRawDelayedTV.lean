module

public import CriticalQueryFrozenRawRecentUnion
@[expose] public section

/-! The fixed-count law can now use the conditional raw-rate bound
after a protected earlier cut directly: adding the recent raw marks
to the observed record costs at most 4*window*beta². -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A H Y : Type*} [Fintype X] [Fintype A] [Fintype H] [Fintype Y]

theorem probability_nonzero_eq_erase {Z : Type*} [Fintype Z] [DecidableEq Z]
    (Q : FiniteLaw Z) (z0 : Z) :
    probability Q (fun z=>z≠z0)=∑ z∈univ.erase z0,Q.mass z := by
  classical
  have hz : (univ : Finset Z).erase z0=(univ : Finset Z).filter (fun z=>z≠z0) := by
    ext z
    simp [mem_erase]
  unfold probability
  rw [hz,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : z≠z0 <;> simp [h]

theorem frozen_numeric_rate_to_recent_raw_step_tv [DecidableEq X] [DecidableEq A] [DecidableEq Y]
    (M : List (C×X)→C→FiniteLaw X)
    (gen : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (J : FiniteLaw H) (n : ℕ) (old : H→List (C×(X×Option A))) (counts : H→Path C n)
    (x0 : Path X n) (v : H→Path X n→A→ℝ) (target : A→ℝ)
    (readout : H×(Path (Option A) n×Option A)→Y)
    (β η : ℝ) (hβ : 0≤β) (hβ1 : β≤1)
    (hv : ∀ h x i,0≤v h x i) (hCap : ∀ h x,(∑ i,v h x i)≤β)
    (hRawCap : ∀ h c,probability (raw h c) (fun a=>a≠none)≤β)
    (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias : ∀ h,hazardL1
       (hazardMean (fixedCountExplicitUpdates M n ((old h).map eraseCountMark) (counts h)) (v h)) target≤η) :
    let U := fun h=>fixedCountExplicitUpdates (fixedCountCausalMarkKernel M
      (fixedCountMaximalRawAttachment M gen raw none)) n (old h) (counts h)
    let R := fun h=>mapLaw (U h) (fun z=>(mapPath Prod.snd n z,mapPath Prod.fst n z))
    let actual := fun h=>mapLaw (join (R h) (fun zx=>categoricalHazard (v h zx.2) (hv h zx.2)
        ((hCap h zx.2).trans hβ1))) (fun zxm=>(zxm.1.1,zxm.2))
    let ideal := fun h=>join (mapLaw (R h) Prod.fst) (fun _=>categoricalHazard target ht hT)
    halfMassL1 (mapLaw (join J actual) readout) (mapLaw (join J ideal) readout)≤
      η+4*(n:ℝ)*β^2 := by
  dsimp only
  let U := fun h=>fixedCountExplicitUpdates (fixedCountCausalMarkKernel M
    (fixedCountMaximalRawAttachment M gen raw none)) n (old h) (counts h)
  let R := fun h=>mapLaw (U h) (fun z=>(mapPath Prod.snd n z,mapPath Prod.fst n z))
  have hF (h : H) : mapLaw (R h) Prod.snd=
      fixedCountExplicitUpdates M n ((old h).map eraseCountMark) (counts h) := by
    dsimp only [R]
    rw [map_comp_law]
    exact fixed_count_causal_mark_labels M (fixedCountMaximalRawAttachment M gen raw none) n (old h) (counts h)
  have hBias' : ∀ h,hazardL1 (hazardMean (mapLaw (R h) Prod.snd) (v h)) target≤η := by
    intro h
    rw [hF]
    exact hBias h
  have h := real_delayed_raw_step_projected_tv J R x0 (constantTrace none n) v target
    readout β η hβ1 hv hCap ht hT hBias'
  apply h.trans
  have hr : (∑ h,J.mass h*(∑ z∈univ.erase (constantTrace none n),(mapLaw (R h) Prod.fst).mass z))≤(n:ℝ)*β := by
    calc
      _≤∑ h,J.mass h*((n:ℝ)*β) := by
        apply sum_le_sum
        intro h _
        apply mul_le_mul_of_nonneg_left _ (J.nonneg h)
        rw [←probability_nonzero_eq_erase]
        dsimp only [R]
        rw [map_comp_law,probability_push_iff (U h) _ (fun z : Path (Option A) n=>z≠constantTrace none n)]
        exact frozen_raw_recent_union M gen raw none β hRawCap n (old h) (counts h)
      _=_ := by rw [←sum_mul,J.total,one_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hr (by positivity : 0≤4*β)) _).trans_eq (by ring)

#print axioms frozen_numeric_rate_to_recent_raw_step_tv
end
end JSP960.CriticalQuery.Predictable
