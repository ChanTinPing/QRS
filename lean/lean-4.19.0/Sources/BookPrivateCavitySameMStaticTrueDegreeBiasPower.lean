module

public import BookPrivateCavitySameMStaticTrueDegreePhysicalBias
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators Topology
open Filter
noncomputable section

theorem degree_energy_bias_scalar (d D op Δ K U e u X : ℝ)
    (hd : 1≤d) (_hK : 0≤K) (hK4 : K≤16)
    (hD : 0≤D) (hD4 : D≤2*d) (hΔ : Δ≤2*d)
    (hop : 0≤op) (he : op≤d*e) (he0 : 0≤e) (he1 : e≤1)
    (hU : 0≤U) (hu : U≤d^3*u)
    (hX : X≤((D+5)*op+(op^2+Δ)/2+(D+5*K+23))*U+d^2*(K+30)*D^2) :
    X/d^5≤8*e*u+106*u/d+184/d := by
  have hd0 : 0<d := by linarith
  have hu0 : 0≤u := by
    by_contra hh
    have hp := mul_neg_of_pos_of_neg (pow_pos hd0 3) (lt_of_not_ge hh)
    linarith only [hU,hu,hp]
  have h1 : (D+5)*op≤7*e*d^2 := by
    have hs : D+5≤7*d := by linarith
    have h := mul_le_mul hs he hop (by positivity : 0≤7*d)
    nlinarith only [h]
  have h2 : op^2≤e*d^2 := by
    have h := pow_le_pow_left₀ hop he 2
    rw [mul_pow] at h
    have hh : e^2≤e := by nlinarith only [mul_nonneg he0 (sub_nonneg.mpr he1)]
    nlinarith only [h,mul_le_mul_of_nonneg_left hh (sq_nonneg d)]
  have h3 : D+5*K+23≤105*d := by linarith
  have hc : (D+5)*op+(op^2+Δ)/2+(D+5*K+23)≤8*e*d^2+106*d := by
    linarith only [h1,h2,h3,hΔ,mul_nonneg he0 (sq_nonneg d)]
  have hP : d^2*(K+30)*D^2≤184*d^4 := by
    have hDsq := pow_le_pow_left₀ hD hD4 2
    have hP := mul_le_mul (show K+30≤46 by linarith) hDsq (sq_nonneg D) (by norm_num : 0≤(46:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left hP (sq_nonneg d)]
  have hM := mul_le_mul hc hu hU (by positivity : 0≤8*e*d^2+106*d)
  apply (div_le_iff₀ (pow_pos hd0 5)).mpr
  calc
    _ ≤ (8*e*d^2+106*d)*(d^3*u)+184*d^4 := by linarith only [hX,hM,hP]
    _ = _ := by field_simp [hd0.ne']; ring

theorem degree_energy_bias_power_bound
    {V : Type*} [Fintype V] [DecidableEq V] (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 2≤Fintype.card V) (Δ ε γ : ℝ) (hγ : 0≤γ)
    (h : let n : ℝ := Fintype.card V
      let d := Real.sqrt n
      let p := observedDensity A
      let D := (n-1)*p
      1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤16 ∧ D≤2*d ∧ Δ≤2*d ∧
      (∀ u,observedDegree A u≤Δ) ∧ degreeEnergy A≤d^3*n^ε ∧
      (∑ u,(centeredDegreeApply A p D u)^2)≤(d*n^(-γ))^2*degreeEnergy A) :
    let n : ℝ := Fintype.card V
    let d := Real.sqrt n
    |physicalC4BridgeBias A|/d^5≤8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ) := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  let p := observedDensity A
  let D := (n-1)*p
  let e := n^(-γ)
  let u := n^ε
  have hN : 2≤n := by dsimp [n]; exact_mod_cast hn
  have hn1 : 1≤n := by linarith
  have hn0 : 0<n := by linarith
  have hd : 1≤d := by simpa [d] using Real.sqrt_le_sqrt hn1
  have hds : d^2=n := Real.sq_sqrt hn0.le
  change 1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤16 ∧ D≤2*d ∧ Δ≤2*d ∧
    (∀ u,observedDegree A u≤Δ) ∧ degreeEnergy A≤d^3*u ∧
    (∑ u, (centeredDegreeApply A p D u)^2)≤(d*e)^2*degreeEnergy A at h
  obtain ⟨hD,hp0,hp1,hK,hD4,hΔ,hDelta,hU,hOp⟩ := h
  have he0 : 0≤e := Real.rpow_nonneg hn0.le _
  have he1 : e≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hγ)
  have hop : 0≤d*e := mul_nonneg (by linarith) he0
  have hB := degreeEnergy_abs_bias_bound A hZ hS hT hn (d*e) Δ 16 hop
    ⟨hD,hp0,hp1,hK,hDelta,hOp⟩
  change |physicalC4BridgeBias A|≤
    ((D+5)*(d*e)+((d*e)^2+Δ)/2+(D+5*16+23))*degreeEnergy A+
    n*(16+30)*D^2 at hB
  rw [←hds] at hB
  have hh := degree_energy_bias_scalar d D (d*e) Δ 16 (degreeEnergy A) e u _ hd
    (by norm_num) (by norm_num) (by linarith) hD4 hΔ hop le_rfl he0 he1
    (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) hU hB
  have heq : 8*e*u+106*u/d+184/d=8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ) := by
    unfold e u d
    have h1 : n^(-γ)*n^ε=n^(ε-γ) := by rw [←Real.rpow_add hn0]; congr 1; ring
    have h2 : n^ε*n^(-(1/2:ℝ))=n^(ε-1/2) := by rw [←Real.rpow_add hn0]; rfl
    rw [Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv,←Real.rpow_neg hn0.le]
    rw [mul_assoc (8:ℝ),h1,mul_assoc (106:ℝ)]
    simp only [one_div,one_mul,neg_mul] at h2 ⊢
    rw [h2]
  exact hh.trans_eq heq

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
