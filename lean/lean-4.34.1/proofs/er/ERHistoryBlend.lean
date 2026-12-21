module

public import ERPriceFibres
public import EROneSide
@[expose] public section

/-! Disintegrating the actual star into a bare input vector and a
mixture of conditioned warning words. Only live records are decoded. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

abbrev bare (n : ℕ) := tensor (fun _ : Fin n => H.ν)

abbrev mixWord (i : Fin n → H.J) :=
  blend (ER.joint (H.U ∘ i)) (conditional hk) (word_cont hk)

abbrev encode (j : Z l) (i : Fin (j.val+1) → H.J) :=
  record (k:=k) i (buildOut (H.build j) i)

theorem star_mix (j : Z l) (f : Star l (Tag H.J k) k j → ℝ) :
    avg (stars hk H.ν H.U H.build j) f =
      avg (bare H (j.val+1)) (fun i => avg (mixWord hk H i) (fun w => f (encode H j i w))) := by
  rw [stars,sample_avg]
  simp only [raw,marked,SATGraph.avg_push,mixWord,blend_avg,bare,encode]

theorem used_mix (j : Z l) (i : Fin (j.val+1) → H.J) (w : Word k (j.val+1))
    (hi : (bare H (j.val+1)).w i ≠ 0) (hw : (mixWord hk H i).w w ≠ 0) :
    (stars hk H.ν H.U H.build j).w (encode H j i w) ≠ 0 := by
  let f (z : Star l (Tag H.J k) k j) : ℝ := if z = encode H j i w then 1 else 0
  have eq : avg (stars hk H.ν H.U H.build j) f =
      (stars hk H.ν H.U H.build j).w (encode H j i w) := by simp [avg,f]
  have nn (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  rw [← eq,star_mix]
  apply ne_of_gt
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun a => (bare H (j.val+1)).w a *
    avg (mixWord hk H a) (fun z => f (encode H j a z)))
    (fun a _ => mul_nonneg (Probe.Law.nonneg _ _) (Probe.nonneg _ fun z => nn _)) (mem_univ i))
  refine mul_pos ((Probe.Law.nonneg _ _).lt_of_ne hi.symm) ?_
  unfold avg
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun z => (mixWord hk H i).w z * f (encode H j i z))
    (fun a _ => mul_nonneg (Probe.Law.nonneg _ _) (nn _)) (mem_univ w))
  simpa only [f,ite_true,mul_one] using ((mixWord hk H i).nonneg w).lt_of_ne hw.symm

#print axioms used_mix
end Response.ERLower.WordKernel
