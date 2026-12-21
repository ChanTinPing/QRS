module

public import CriticalQueryActualLateNativeCyclicPGWPhysical
public import CriticalQueryActualLateNativeCyclicPGWCosts0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section
universe u v

set_option maxHeartbeats 7200000 in
theorem native_0795_planted_physical_to_pgw_uniform
    (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∃ η>0,∀ᶠ R : ℝ in atTop,
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (Ω : Type v) [Fintype Ω] [DecidableEq Ω]
      (G : SimpleGraph V) [DecidableRel G.Adj], NoTriangle G →
    ∀ (P : FiniteLaw Ω) (K : Ω→Finset V) (r B : ℕ) (hr : r≤Fintype.card V) (d : V)
      (D μ lam : ℝ) (φ : V→ℝ),
      let T := nativePlantedHorizon0795 A R
      let ν := ((r:ℝ)/Fintype.card V)*lam
      let rb := 2*(12288/R^2)/(1-ν)
      R^2/2≤(Fintype.card V:ℝ)→(Fintype.card V:ℝ)≤R^2→R/2≤(r:ℝ)→(r:ℝ)≤2*R→
      (∀ ω,((K ω).card:ℝ)≤R^(21/100:ℝ))→
      0<D→D≤2*R→1/64≤μ→∀ (hμ0 : 0≤μ),
      |((r:ℝ)/Fintype.card V)*D-μ|≤η*R^(-41/200:ℝ)→
      (∀ x,R/8≤degreeReal G x∧degreeReal G x≤2*R)→
      (∑ x : V,(degreeReal G x/D-1)^2)≤(Fintype.card V:ℝ)*η*R^(-41/100:ℝ)→
      (B:ℝ)≤R^(1/200:ℝ)→(∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)→
      0<lam→(∀ x,1/2≤φ x∧φ x≤2)→
      (∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)→
      R^(-41/200:ℝ)/128≤1-ν→
      (∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤rb)→
      EventTVBound (nativeCyclicPhysicalCanvas P G K r T hr d).mass
        (nativeCyclicIdealPgwCanvas P G K r ⌈2*R⌉₊ T d μ hμ0).mass
        (3221225472/A+ε) := by
  let e := min 1 ((ε/4)^2)
  let L := 512*(A+1)+13194139533312
  let η := min 1 (ε*e/(8*L))
  have hL : 0<L := by unfold L; positivity
  have he : 0<e := lt_min (by norm_num) (by positivity)
  have heS : √e≤ε/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,min_le_right _ _⟩
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  have hηL : L*η≤ε*e/8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (ε*e/(8*L))) hL.le
    exact h.trans_eq (by field_simp; ring)
  refine ⟨η,hη,?_⟩
  have hSeed := native_eventual_power_domination (1/A) (21/100) (41/100) (by norm_num)
  filter_upwards [native_0795_planted_pgw_room A η hA hη,
    native_0795_planted_pgw_base_cost A η (ε*e/8) hA hη (by positivity),
    native_cyclic_packet_numeric_tails A (ε/4) hA (by positivity),hSeed,
    eventually_ge_atTop (1:ℝ)] with R hRoom hBase hSc hSeed hR
  intro V _ _ Ω _ _ G _ hTF P K r B hr d D μ lam φ T ν rb
    hVlo hVhi hrLo hrHi hKL hD hDU hμ hμ0 hCal hDeg hF hB hCode hlam hφ hev hGap hRoot
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hνg : 0<1-ν := (show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hGap
  obtain ⟨hLr,_,_,hTlo,hT0,hPop0,_,_,hExtra⟩ := hSc
  have hTpos : 0<(T:ℝ) := Nat.cast_pos.mpr hT0
  have hK (ω : Ω) : (K ω).card≤r∧(K ω).card≤T := by
    have hS := mul_le_mul_of_nonneg_left hSeed hA.le
    have hEq : A*(1/A*R^(21/100:ℝ))=R^(21/100:ℝ) := by field_simp
    rw [hEq] at hS
    exact ⟨Nat.cast_le.mp ((hKL ω).trans (hLr.trans hrLo)),
      Nat.cast_le.mp ((hKL ω).trans (hS.trans hTlo))⟩
  have hCard (ω : Ω) : ((univ:Finset V)\K ω).card=Fintype.card V-(K ω).card := by
    rw [card_sdiff (subset_univ _),card_univ]
  have hNorm (ω : Ω) :
      let H := (((univ:Finset V)\K ω).card:ℝ)
      let k := ((r-(K ω).card:ℕ):ℝ)
      let q₀ := k/H
      let N := R^2/4
      let J := 2*η*R^(-41/200:ℝ)
      let b := ((K ω).card:ℝ)+(T:ℝ)*(B:ℝ)
      let qmin := 1/(3*R)
      k<N ∧ N+2*R+(T:ℝ)*(2*R)≤H ∧ qmin*H≤k-(T:ℝ) ∧
      b≤R/16 ∧ 1/64≤(R/8-b)*qmin ∧ q₀≤4/R ∧ |q₀*D-μ|≤J := by
    dsimp only
    rw [hCard]
    obtain ⟨_,_,a,b,c,d,f,_,g,h⟩ := hRoom (Fintype.card V) r (K ω).card D B μ
      hVlo hVhi hrLo hrHi (hKL ω) hD.le hDU (by positivity) hB hCal
    exact ⟨a,b,c,d,f,g,h⟩
  have hPop (ω : Ω) : R^2/4+(T:ℝ)*⌈2*R⌉₊≤(((univ:Finset V)\K ω).card:ℝ) := by
    rw [hCard,Nat.cast_sub (card_le_univ (K ω))]
    linarith only [hPop0,hVlo,hKL ω]
  let J := 2*η*R^(-41/200:ℝ)
  let C := nativeCyclicPlantedPgwBase R T B J
  let f := fun x=>(degreeReal G x/D-1)^2
  have hTV := native_cyclic_physical_canvas_to_ideal_pgw P G hTF K r B ⌈2*R⌉₊ T hr hT0 d
    R D J μ lam rb e hR0 hD hDU hμ hμ0 hlam (by positivity) he φ hφ hev (sub_pos.mp hνg)
    hK hRoot hDeg hCode (by omega) hNorm hPop
  have hCosts := native_0795_planted_pgw_perron_costs R T η ν (∑ x,f x) (Fintype.card V)
    hR0 hTpos hη.le hVhi hF hGap
  have hReach : 2*(4*rb*(Fintype.card V:ℝ)/(1-ν)/(T:ℝ))≤3221225472/A := by
    refine hCosts.1.trans ?_
    have hN : 0<A*R^(41/100:ℝ) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hN hTlo).trans_eq ?_
    field_simp
    ring
  have hExtra' : (T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/(R^2/4)))≤ε/4 := by
    have h := mul_le_mul hB (div_le_div_of_nonneg_right hrHi (by positivity : 0≤R^2/4))
      (show 0≤(r:ℝ)/(R^2/4) by positivity) (by positivity)
    have hh : (T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/(R^2/4)))≤
        (T:ℝ)*((T:ℝ)*R^(1/200:ℝ)*((2*R)/(R^2/4))) := by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T)) (Nat.cast_nonneg T))
    exact hh.trans hExtra
  have hLocal : ((T:ℝ)*C+8192*(4*rb*(∑ x,f x)/(1-ν)))/e≤ε/4 := by
    apply (div_le_iff₀ he).mpr
    have hB' : (T:ℝ)*C≤ε*e/8+512*(A+1)*η^2 := hBase B (by positivity) hB
    have hPour : η^2≤η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
    have hW := mul_le_mul_of_nonneg_left hPour (show 0≤512*(A+1) by positivity)
    unfold L at hηL
    have hZ : 8192*(4*rb*(∑ x,f x)/(1-ν))≤13194139533312*η := hCosts.2
    nlinarith only [hηL,hB',hW,hZ]
  dsimp only at hTV
  intro X
  exact (hTV X).trans (by linarith only [hReach,hLocal,heS,hExtra',hε])

#print axioms native_0795_planted_physical_to_pgw_uniform
end
end JSP960.CriticalQuery.FixedSample

