module

public import BookPrivateCavitySameMStaticTrueDegreeBiasWindow
public import BookPrivateCavitySameMStaticObservedSpectralRelabel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.CriticalQuery.FixedSample
open scoped Classical Topology
noncomputable section

theorem degree_gate_spectral_on_energy {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hs : ∀ x y,A x y=A y x) (hz : ∀ x,A x x=false)
    (hn : 2≤Fintype.card V) (B : ℝ)
    (hB : forestSpectralOpOK univ (staticBoolSimpleGraph A hs hz) B) :
    let p := observedDensity A
    let D := ((Fintype.card V:ℝ)-1)*p
    (∑ v,(centeredDegreeApply A p D v)^2)≤B*degreeEnergy A := by
  intro p D
  let f := degreeDelta A D
  have hZ : (∑ v,f v)=0 := observedDegree_centered_zero A hn
  have H := hB f
  let G := staticBoolSimpleGraph A hs hz
  let b := forestActualMeanDegree univ G/((univ : Finset V).card:ℝ)
  have hEq (z : V) :
      forestKernelApply univ (fun x y=>forestAdjMatrix G x y-b) f z =
        centeredDegreeApply A p D z := by
    rw [centeredDegreeApply_eq A p D hZ]
    unfold forestKernelApply degreeApply
    simp_rw [sub_mul,sum_sub_distrib,←mul_sum,hZ,mul_zero,sub_zero]
    apply sum_congr rfl
    intro x _
    have he : forestAdjMatrix G z x=edgeWeight A x z := by
      cases hx : A z x <;> simp [forestAdjMatrix,G,staticBoolSimpleGraph,edgeWeight,hx,←hs z x]
    rw [he]
  change forestSq univ (forestKernelApply univ (fun x y=>forestAdjMatrix G x y-b) f)≤_ at H
  simpa only [forestSq,hEq] using! H

theorem degree_gate_C4_window_of_natural_inputs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hz : ∀ v,A v v=false) (hs : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 6≤Fintype.card V) (ε γ : ℝ) (hγ : 0≤γ)
    (hd : let d := Real.sqrt (Fintype.card V:ℝ)
      ∀ v,(7/10:ℝ)*d≤observedDegree A v ∧ observedDegree A v≤(143/200:ℝ)*d)
    (hU : degreeEnergy A≤(Real.sqrt (Fintype.card V:ℝ))^3*(Fintype.card V:ℝ)^ε)
    (hSpec : forestSpectralOpOK univ (staticBoolSimpleGraph A hs hz)
      ((Real.sqrt (Fintype.card V:ℝ)*(Fintype.card V:ℝ)^(-γ))^2))
    (hRate : let n : ℝ := Fintype.card V
      8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<1/8192) :
    c4BiasWindowBad A=false := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  let p := observedDensity A
  let D := (n-1)*p
  let Δ := (143/200:ℝ)*d
  have hN : (6:ℝ)≤n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0<n := by linarith
  have hD2 : d^2=n := Real.sq_sqrt hn0.le
  have hd2 : 2≤d := (Real.le_sqrt (by norm_num : 0≤(2:ℝ)) hn0.le).mpr (by linarith)
  have hsum := observedDegree_centered_zero A (by omega : 2≤Fintype.card V)
  have hsum' : (∑ u,observedDegree A u)=n*D := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_eq_zero] at hsum
    exact hsum
  have hLo : (7/10:ℝ)*d≤D := by
    have H := sum_le_sum (s:=(univ : Finset V)) fun x _=>(hd x).1
    rw [hsum',sum_const,card_univ,nsmul_eq_mul] at H
    exact (mul_le_mul_iff_right₀ hn0).mp H
  have hHi : D≤Δ := by
    have H := sum_le_sum (s:=(univ : Finset V)) fun x _=>(hd x).2
    rw [hsum',sum_const,card_univ,nsmul_eq_mul] at H
    exact (mul_le_mul_iff_right₀ hn0).mp H
  have hRel : p=D/(n-1) := by
    apply (eq_div_iff (by linarith : n-1≠0)).mpr
    dsimp only [D]
    ring
  have hP : 0≤p := by rw [hRel]; exact div_nonneg (by linarith) (by linarith)
  have hp1 : p≤1 := by
    rw [hRel]
    apply (div_le_iff₀ (by linarith : 0<n-1)).mpr
    dsimp only [Δ] at hHi
    nlinarith only [hHi,hD2,hd2,mul_nonneg (show 0≤d by linarith) (show 0≤d-2 by linarith)]
  have hK : D*p≤16 := by
    rw [hRel,←mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<n-1)).mpr
    have hi : D≤d := by dsimp only [Δ] at hHi; linarith
    have H := pow_le_pow_left₀ (show 0≤D by linarith) hi 2
    rw [hD2] at H
    nlinarith only [H,hN]
  apply degree_gate_C4_bias_window_of_energy A hz hs hT hn Δ ε γ hγ _ hRate
  have hd1 : 1≤D := by linarith only [hLo,hd2]
  have hdLo : d/2≤D := by linarith only [hLo,hd2]
  have hDelta : Δ≤2*d := by dsimp only [Δ]; linarith only [hd2]
  exact ⟨hd1,hdLo,hP,hp1,hK,hHi.trans hDelta,hDelta,
    fun v=>(hd v).2,hU,degree_gate_spectral_on_energy A hs hz (by omega) _ hSpec⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
