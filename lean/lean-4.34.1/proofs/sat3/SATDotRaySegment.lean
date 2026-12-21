module

public import SATDotRayCumulative
@[expose] public section
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open MeasureTheory Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate in_box)
open Response.SATModel.Field (Row endpoints)

def cap124 (k : ℕ) : ℕ := if k ≤ 122 then rayUpper k else
  if k = 123 then 25344317 else 25077005

private def rayTest (k : ℕ) (rs : Row × Row) : Bool :=
  let r := rs.1
  let s := rs.2
  decide (0 < r.1 ∧ r.1 < s.1 ∧ r.1 ≤ k ∧ k ≤ s.1 ∧
    ((s.1-k:ℕ):ℤ) * r.2.2 + ((k-r.1:ℕ):ℤ) * s.2.2 ≤
       ((s.1-r.1:ℕ):ℤ) * (cap124 k:ℤ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem all124 :
    (List.range 124).all (fun i => (orbitRows.zip orbitRows.tail).any (rayTest (i+1))) = true := by
  decide +kernel

theorem chord {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 124) :
    gramOldMoment prior k ≤ (cap124 k:ℝ)/10^10 := by
  have hu : (orbitRows.zip orbitRows.tail).any (rayTest k) = true := by
    have he := List.all_eq_true.mp all124 (k-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hk] using he
  obtain ⟨⟨r,s⟩,hp,ht⟩ := List.any_eq_true.mp hu
  have hr : r ∈ orbitRows := (List.of_mem_zip hp).1
  have hs : s ∈ orbitRows := List.mem_of_mem_tail (List.of_mem_zip hp |>.2)
  unfold rayTest at ht
  dsimp only at ht
  obtain ⟨ha,hb,h₁,h₂,hU⟩ := of_decide_eq_true ht
  have hc := curve_moment_chord prior (i:=k-r.1) (b:=s.1-r.1) ha (by omega) (by omega)
  rw [Nat.add_sub_of_le h₁,Nat.add_sub_of_le hb.le] at hc
  have h₃ := mul_le_mul_of_nonneg_left (endpoints in_box hr).2 (Nat.cast_nonneg (s.1-k) (α:=ℝ))
  have h₄ := mul_le_mul_of_nonneg_left (endpoints in_box hs).2 (Nat.cast_nonneg (k-r.1) (α:=ℝ))
  have h₅ : ((s.1-k:ℕ):ℝ) * (r.2.2:ℝ) + ((k-r.1:ℕ):ℝ) * (s.2.2:ℝ) ≤
       ((s.1-r.1:ℕ):ℝ) * (cap124 k:ℝ) := by exact_mod_cast hU
  have h₆ : (0:ℝ) < (s.1-r.1:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hb)
  change Response.SATModel.moment prior k ≤ _
  apply le_of_mul_le_mul_left _ h₆
  rw [Nat.cast_sub h₂] at h₃ h₅
  rw [Nat.cast_sub h₁] at h₄ h₅ hc
  rw [Nat.cast_sub hb.le] at h₅ hc ⊢
  linarith only [h₃,h₄,h₅,hc]


theorem segment {C n m N B : ℝ}
    (hc : 0 ≤ C) (hn : 0 ≤ n) (hnm : n ≤ m) (hnN : n ≤ N)
    (hmB : m ≤ B) (hN : 0 < N)
    (h₁ : C * (N+N)^2 ≤ (rayR-1/3)*N + (rayR-2/3)*N)
    (h₂ : C * (B+N)^2 ≤ (rayR-1/3)*B + (rayR-2/3)*N) :
    C * (m+n)^2 ≤ (rayR-1/3)*m + (rayR-2/3)*n := by
  have hr : rayR - 2/3 ≤ 0 := by norm_num [rayR]
  have step {z : ℝ} (hz : n ≤ z)
      (h : C * (m+z)^2 ≤ (rayR-1/3)*m + (rayR-2/3)*z) :
      C * (m+n)^2 ≤ (rayR-1/3)*m + (rayR-2/3)*n := by
    apply le_trans _ (le_trans h (add_le_add le_rfl (mul_le_mul_of_nonpos_left hz hr)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (hn.trans hnm) hn)
      (by linarith only [hz]) _) hc
  rcases le_or_gt m N with hm|hm
  · apply step hnm
    apply le_of_mul_le_mul_left _ hN
    have hsd : 0 ≤ 4 * C * N * m * (N-m) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hN.le)
        (hn.trans hnm)) (sub_nonneg.mpr hm)
    linarith only [hsd,mul_le_mul_of_nonneg_left h₁ (hn.trans hnm)]
  · apply step hnN
    have hb := hm.trans_le hmB
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    have hsd : 0 ≤ C*(m-N)*(B-m)*(B-N) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hm.le))
        (sub_nonneg.mpr hmB)) (sub_nonneg.mpr hb.le)
    linarith only [hsd,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hmB),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hm.le)]
#print axioms chord
#print axioms segment
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
