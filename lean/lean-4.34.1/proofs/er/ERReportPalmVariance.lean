module

public import ERReportPalmNegative
public import Response.ERLower.HeadMoments
@[expose] public section

/-! L1 error of a public group inside one symbol bucket, under the
actual uniform compatible fixed-stock matching. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S : Type} [Fintype S] [Fintype A] {rev : A → A} {word : S → A} {k : A → ℕ}
  (hr : Function.Involutive rev) [Nonempty (Pool rev word k)]

def groupCount (s : A) (G : Finset (Col word s)) (P : Pool rev word k) : ℝ :=
  ∑ i ∈ G, hit P i.val

include hr in
private theorem group_one (s : A) (i : Col word s) :
    avg (uniform (Pool rev word k)) (fun P => hit P i.val) =
      (k s : ℝ) / Fintype.card (Col word s) := by
  have e := one_hole_probability (w:=word) (k:=k) hr i.val
  have hc : Fintype.card {j : S // word j = word i.val} = Fintype.card (Col word s) := by
    rw [i.property]
  unfold hit
  rw [e,hc,i.property]

include hr in
theorem groupCount_L1 (s : A) (G : Finset (Col word s)) :
    avg (uniform (Pool rev word k)) (fun P => |groupCount s G P -
        G.card * ((k s : ℝ) / Fintype.card (Col word s))|) ≤ Real.sqrt (k s : ℝ) := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hG
    have hN : Nonempty (Col word s) := ⟨i₀⟩
    let N : ℝ := Fintype.card (Col word s)
    let μ : ℝ := (k s : ℝ)/N
    let q := uniform (Pool rev word k)
    let C := groupCount (word := word) (rev := rev) (k := k) s G
    let b : ℝ := G.card * μ
    have hN' : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
    have hb₀ : 0 ≤ b := by unfold b μ; positivity
    have hμ₀ : 0 ≤ μ := by unfold μ; positivity
    have one (i : Col word s) : avg q (fun P => hit P i.val) = μ := group_one (k := k) hr s i
    have hμ₁ : μ ≤ 1 := (one i₀) ▸ ((Probe.mono q
      (fun P => show hit P i₀.val ≤ 1 by unfold hit; split <;> norm_num)).trans_eq (avg_const q 1))
    have hmean : avg q C = b := by
      unfold C groupCount
      rw [avg_finset_sum']
      simp only [one, sum_const, nsmul_eq_mul, b]
    have each (i : Col word s) (hi : i ∈ G) :
        (∑ j ∈ G, avg q (fun P => hit P i.val * hit P j.val)) ≤ μ + (G.card-1) * μ^2 := by
      rw [← sum_erase_add (s := G) (fun j : Col word s => avg q (fun P => hit P i.val * hit P j.val)) hi]
      have hd : avg q (fun P => hit P i.val * hit P i.val) = μ := by
        have e (P : Pool rev word k) : hit P i.val * hit P i.val = hit P i.val := by
          unfold hit; split <;> norm_num
        simp_rw [e]
        exact one i
      rw [hd]
      have hle : (∑ j ∈ G.erase i, avg q (fun P => hit P i.val * hit P j.val)) ≤
          ∑ _j ∈ G.erase i, μ^2 :=
        sum_le_sum (fun j hj => physical_holes_negative hr s i j (mem_erase.mp hj).1)
      have he : (∑ _j ∈ G.erase i, μ^2) = (G.card-1)*μ^2 := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi, Nat.cast_sub (Nat.succ_le_of_lt (card_pos.mpr ⟨i₀,hi₀⟩)),
          Nat.cast_one]
      rw [he] at hle
      linarith only [hle]
    have hsecond : avg q (fun P => C P ^ 2) ≤ G.card * (μ + (G.card-1)*μ^2) := by
      simp only [C,groupCount,pow_two,sum_mul,mul_sum,avg_finset_sum']
      have hh := sum_le_sum (s:=G) each
      simpa only [sum_const,nsmul_eq_mul,pow_two,mul_comm] using hh
    have hv : avg q (fun P => (C P-b)^2) = avg q (fun P => C P^2) - b^2 := by
      have e (P : Pool rev word k) : (C P-b)^2 = C P^2 - (2*b)*C P + b^2 := by ring
      simp_rw [e,Probe.add,Observation.avg_sub,Probe.scale,avg_const,hmean]
      ring
    have hvar : avg q (fun P => (C P-b)^2) ≤ b := by
      rw [hv]
      unfold b
      nlinarith only [hsecond, mul_nonneg (Nat.cast_nonneg (G.card)) (sq_nonneg μ)]
    have hbk : b ≤ k s := by
      unfold b μ
      rw [mul_comm,div_mul_eq_mul_div]
      apply div_le_iff₀ hN' |>.mpr
      exact mul_le_mul_of_nonneg_left (by unfold N; exact_mod_cast Finset.card_le_univ G) (by positivity)
    have hs := sq_mean q (fun P => |C P-b|)
    simp only [sq_abs] at hs
    change avg q (fun P => |C P-b|) ≤ _
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    exact hs.trans (hvar.trans hbk)
  · have hz : G = ∅ := not_nonempty_iff_eq_empty.mp hG
    subst G
    simp [groupCount]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.groupCount_L1
