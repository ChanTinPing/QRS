module

public import TrueFourCycleTriangleFreeTrace
@[expose] public section

/-! Recenter the actual graph using only its relative edge density,
maximum degree, and empirical square degree spread. Triangles
vanish in that very same graph; no comparison of two histories
is involved. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem centered_signed_rows (A : V → V → Bool) (h0 : ∀ a,A a a=false) (p : ℝ) (a : V) :
    signedRows (centeredAdjacency A p) a=observedDegree A a-((Fintype.card V:ℝ)-1)*p := by
  have h (b : V) : centeredAdjacency A p a b =
      edgeWeight A a b-(if a=b then (0:ℝ) else 1)*p := by
    by_cases e : a=b
    · subst b
      simp [edgeWeight,h0]
    · simp [centeredAdjacency,edgeWeight,e]
  have k (b : V) : (if a=b then (0:ℝ) else 1)=1-(if a=b then 1 else 0) := by split <;> norm_num
  unfold signedRows
  simp_rw [h,Finset.sum_sub_distrib,←Finset.sum_mul,k,Finset.sum_sub_distrib]
  change observedDegree A a - _ = _
  simp

omit [Fintype V] in
theorem centered_signed_unit (A : V → V → Bool) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : V) : |centeredAdjacency A p a b| ≤ 1 := by
  by_cases h : a=b
  · simp [h]
  cases e : A a b <;> simp [centeredAdjacency,h,e,abs_neg,abs_of_nonneg hp,hp1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem density_recenter_from_degree_energy
    (A : V → V → Bool) (h0 : ∀ a,A a a=false) (hS : ∀ a b,A a b=A b a)
    (hT : noTriple A) (hn : 2 ≤ Fintype.card V)
    (δ C : ℝ) (hC : 0 ≤ C)
    (hδ : |δ| ≤ (Fintype.card V:ℝ)^(-(7/10:ℝ)))
    (hp0 : 0 ≤ observedDensity A) (hp1 : observedDensity A ≤ 1)
    (hp : (Fintype.card V:ℝ)*observedDensity A ≤ C*Real.sqrt (Fintype.card V:ℝ))
    (hDeg : ∀ a,observedDegree A a≤ C*Real.sqrt (Fintype.card V:ℝ))
    (hEnergy : (∑ a,(observedDegree A a-((Fintype.card V:ℝ)-1)*observedDensity A)^2)
      ≤ C*(Fintype.card V:ℝ)*Real.sqrt (Fintype.card V:ℝ)) :
    |signedC4 (centeredAdjacency A (observedDensity A-δ)) -
      signedC4 (centeredAdjacency A (observedDensity A))| ≤
      (2*(24*C^2+13*C)+1)*(Fintype.card V:ℝ)^(13/10:ℝ) := by
  let p := observedDensity A
  let B := centeredAdjacency A p
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  let Δ := C*s
  let R := Δ+n*p
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (Fintype.card V:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hn0 : 0 < n := by linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2=n := Real.sq_sqrt hn0.le
  have hsle : s≤n := by
    have hs1 : 1≤s := (Real.le_sqrt (by norm_num) hn0.le).mpr (by linarith)
    nlinarith only [hsq,mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hΔ : 0≤Δ := mul_nonneg hC hs
  have hR : 0≤R := add_nonneg hΔ (mul_nonneg hn0.le hp0)
  have hur : R≤2*C*s := by
    have h : n*p≤C*s := hp
    unfold R Δ
    linarith
  have hR2 : R^2≤4*C^2*n := by
    apply (pow_le_pow_left₀ hR hur 2).trans_eq
    calc
      (2*C*s)^2 = 4*C^2*s^2 := by ring
      _ = _ := by rw [hsq]
  have hRow (a : V) : (∑ b,|B a b|)≤R := by
    refine (Finset.sum_le_sum fun b _ => absolute_centered_entry A hp0 a b).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact add_le_add_right (hDeg a) (n*p)
  have hSum : ∑ a,signedRows B a=0 := by
    simp_rw [B,centered_signed_rows A h0]
    exact observedDegree_centered_zero A hn
  have hE : signedRowEnergy B ≤ C*n*s := by
    simpa only [signedRowEnergy,B,centered_signed_rows A h0] using hEnergy
  have hTr := triangle_free_signed_trace_budget A h0 hS
    (fun a b c _ _ _ h => hT a b c h.1 h.2.1 h.2.2) p Δ hp0 hΔ hDeg
  have hTr' : |signedTriTrace B|≤3*n*R^2 := by
    apply hTr.trans
    change 3*p*n*R^2 ≤ 3*n*R^2
    calc
      _ = p*(3*n*R^2) := by ring
      _ ≤ 1*(3*n*R^2) := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = _ := one_mul _
  have hP := signed_shift_path_budget B R hR (centeredAdjacency_diag A p)
    (centeredAdjacency_symm A hS p) (centered_signed_unit A p hp0 hp1) hRow
  have hQ := signed_shift_pair_budget B R (centeredAdjacency_diag A p)
    (centeredAdjacency_symm A hS p) hSum (centered_signed_unit A p hp0 hp1) hRow
  have L_nonneg : 0 ≤ 24*C^2+13*C := by positivity
  apply recenter_error_from_signed_paths A h0 hn δ _ L_nonneg hδ
  · change |signedShiftPath B|≤(24*C^2+13*C)*n^2
    have hER : R*signedRowEnergy B ≤ 2*C^2*n^2 := by
      have hnE : 0≤signedRowEnergy B := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine (mul_le_mul hur hE hnE (by positivity : 0≤2*C*s)).trans_eq ?_
      calc
        2*C*s*(C*n*s)=2*C^2*n*s^2 := by ring
        _=_ := by rw [hsq]; ring
    have hRN : n*R≤2*C*n^2 := by
      refine (mul_le_mul_of_nonneg_left hur hn0.le).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hsle (show 0≤2*C*n by positivity)]
    have hN2R : n*R^2≤4*C^2*n^2 := by
      exact (mul_le_mul_of_nonneg_left hR2 hn0.le).trans_eq (by ring)
    change 2*|signedShiftPath B| ≤ R*signedRowEnergy B+n*(2*R^2+R)+|signedTriTrace B| at hP
    nlinarith only [hP,hTr',hER,hRN,hN2R,show 0≤C*n^2 by positivity,
      show 0≤C^2*n^2 by positivity]
  · have hRFive : n^(5/2:ℝ) = n^2*s := by
      rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add hn0,Real.rpow_two,
        ←Real.sqrt_eq_rpow]
    change |signedShiftPair B|≤(24*C^2+13*C)*n^(5/2:ℝ)
    rw [hRFive]
    change 2*|signedShiftPair B| ≤ (n+5)*signedRowEnergy B+(n+4)*n*R at hQ
    have hh1 : (n+5)*signedRowEnergy B ≤ 6*C*(n^2*s) := by
      have h1 := mul_le_mul_of_nonneg_left hE (show 0≤n+5 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show n+5≤6*n by linarith) (by positivity : 0≤C*n*s)
      exact (h1.trans h2).trans_eq (by ring)
    have hh2 : (n+4)*n*R≤10*C*(n^2*s) := by
      have h1 := mul_le_mul_of_nonneg_left hur (by positivity : 0≤(n+4)*n)
      have h2 := mul_le_mul_of_nonneg_right (show n+4≤5*n by linarith) (by positivity : 0≤n*(2*C*s))
      exact (h1.trans (by simpa only [mul_assoc] using h2)).trans_eq (by ring)
    nlinarith only [hQ,hh1,hh2,show 0≤C*(n^2*s) by positivity,
      show 0≤C^2*(n^2*s) by positivity]

end
end JSP960.TrueFourCycle

