module

public import RemovalTerminalLawEarlyTrackingBFLRoleStripFinite
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem finite_moving_signed_expectation {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (Y : ι→ℝ) (X σ B B' : ℝ) (hB : B≠0) (hB' : B'≠0) :
    (∑ j∈P,(σ*Y j/B'-σ*X/B))/(P.card:ℝ) =
      σ*(X+(∑ j∈P,(Y j-X))/(P.card:ℝ))/B'-σ*X/B := by
  have hc : (0:ℝ)<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  field_simp [hc.ne',hB,hB']
  ring

/-- One realised physical step under the role ledger. The right-hand
hypotheses are the separate role budget and the binomial change of ζ S,
not a postulated inequality for the normalised stopped drift. -/
theorem bflRole_moving_normalized_mean {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    {κ : Type*} (Fset : Finset κ) (hF : Fset.card≤2)
    (Y : ι→ℝ) (F : κ→ℝ) (σ rate X B B' : ℝ) (e : ℕ)
    (hσ : |σ|=1) (hr : 0≤rate) (hr' : rate≤1) (hE : 1≤e)
    (hB : 0<B) (hB' : 0<B')
    (hMove : B'=B*(1-rate)^(e-1))
    (hXL : (1-1/(4*(e:ℝ)))*B≤σ*X) (hXU : σ*X≤B)
    (hTerm : ∀ j∈Fset,-(1+(1/64:ℝ))*rate*B*(P.card:ℝ)/3≤σ*F j)
    (hRaw : |(∑ j∈P,(Y j-X))/(P.card:ℝ)+rate*(e:ℝ)*X+
      (∑ j∈Fset,F j)/(P.card:ℝ)|≤rate*B/64) :
    (∑ j∈P,(σ*Y j/B'-σ*X/B))/(P.card:ℝ)≤0 := by
  rw [finite_moving_signed_expectation P hP Y X σ B B' hB.ne' hB'.ne']
  have hQ : (0:ℝ)<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have he : (0:ℝ)<e := by exact_mod_cast (show 0<e by omega)
  let Δ := (∑ j∈P,(Y j-X))/(P.card:ℝ)
  have hI := bflRole_strip_drift_bound Fset hF F Δ rate (e:ℝ) X
    (P.card:ℝ) B σ (rate*B/64) (1/64) hσ hQ he hr hB.le (by norm_num)
    hXL hTerm hRaw
  have hI' : σ*Δ+rate*((e:ℝ)-1)*B≤0 := by
    have hN : 0≤rate*B := mul_nonneg hr hB.le
    linarith only [hI,hN]
  have hMon : B'≤B := by
    rw [hMove]
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (sub_nonneg.mpr hr') (by linarith only [hr] : 1-rate≤1)) hB.le
  have hMove' : B-B'≤rate*((e:ℝ)-1)*B := by
    rw [hMove]
    have H := bflRole_barrier_move (e-1) rate B hr hr' hB.le
    rw [Nat.cast_sub hE,Nat.cast_one] at H
    simpa only [mul_comm ((e:ℝ)-1) rate] using H
  exact bflRole_normalized_strip_nonpositive X Δ B B' σ hB hB' hMon hXU
    (by linarith only [hI',hMove'])

end JSP960.RemovalTerminalLaw
