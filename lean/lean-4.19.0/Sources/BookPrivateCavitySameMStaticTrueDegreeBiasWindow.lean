module

public import BookPrivateCavitySameMStaticTrueDegreeBiasPower
public import BookPrivateCavitySameMStaticPhysicalSeparation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem degree_gate_C4_bridge_scale_lower {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hn : 6≤Fintype.card V)
    (hMean : Real.sqrt (Fintype.card V:ℝ)/2≤((Fintype.card V:ℝ)-1)*observedDensity A)
    (hp : 0≤observedDensity A) :
    (Real.sqrt (Fintype.card V:ℝ))^5/1024≤physicalC4BridgeScale A := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  let p := observedDensity A
  have hn' : 6≤n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0<n := by linarith
  have hd : 0<d := Real.sqrt_pos.mpr hn0
  have hs : d^2=n := Real.sq_sqrt hn0.le
  change d/2≤(n-1)*p at hMean
  have hP : (1/(2*d))≤p := by
    apply (div_le_iff₀ (by positivity : 0<2*d)).mpr
    have h1 : d/2≤n*p := by linarith only [hMean,hp]
    rw [←hs,pow_two] at h1
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [h1]
  have h1 : n/2≤n-1 := by linarith
  have h2 : n/2≤n-2 := by linarith
  have h3 : n/2≤n-3 := by linarith
  have h0 : 0≤n/2 := by linarith
  have hPow := pow_le_pow_left₀ (show 0≤1/(2*d) by positivity) hP 5
  unfold physicalC4BridgeScale centeredC4Capacity
  change d^5/1024≤4*(n-3)*(n*(n-1)*(n-2)*(n-3)*p^5/8)
  calc
    _ = 4*(n/2)*(n*(n/2)*(n/2)*(n/2)*(1/(2*d))^5/8) := by
      rw [←hs]
      field_simp [hd.ne']
      ring
    _ ≤ _ := by
      have hN1 : 0≤n-1 := by linarith
      have hN2 : 0≤n-2 := by linarith
      have hN3 : 0≤n-3 := by linarith
      gcongr

theorem degree_gate_C4_bias_window_of_energy {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 6≤Fintype.card V) (Δ ε γ : ℝ) (hγ : 0≤γ)
    (h : let n : ℝ := Fintype.card V
      let d := Real.sqrt n
      let p := observedDensity A
      let D := (n-1)*p
      1≤D ∧ d/2≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤16 ∧ D≤2*d ∧ Δ≤2*d ∧
      (∀ u,observedDegree A u≤Δ) ∧ degreeEnergy A≤d^3*n^ε ∧
      (∑ u,(centeredDegreeApply A p D u)^2)≤(d*n^(-γ))^2*degreeEnergy A)
    (hRate : let n : ℝ := Fintype.card V
      8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<1/8192) :
    c4BiasWindowBad A=false := by
  obtain ⟨hD,hMin,hp0,hp1,hK,hD4,hΔ,hd,hU,hOp⟩ := h
  have hScale := degree_gate_C4_bridge_scale_lower A hn hMin hp0
  have hErr := degree_energy_bias_power_bound A hZ hS hT (by omega : 2≤Fintype.card V) Δ ε γ hγ
    ⟨hD,hp0,hp1,hK,hD4,hΔ,hd,hU,hOp⟩
  let d := Real.sqrt (Fintype.card V:ℝ)
  have hd0 : 0<d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<Fintype.card V by omega))
  have hB : |physicalC4BridgeBias A|<d^5/8192 := by
    have hR := hErr.trans_lt hRate
    have hU := (div_lt_iff₀ (pow_pos hd0 5)).mp hR
    linarith only [hU]
  unfold c4BiasWindowBad
  simp only [decide_eq_false_iff_not,not_not]
  constructor
  · exact (by positivity : 0<d^5/1024).trans_le hScale
  · linarith only [hB,hScale]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
