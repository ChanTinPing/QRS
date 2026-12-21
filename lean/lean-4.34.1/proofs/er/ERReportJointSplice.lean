module

public import ERReportRootBias
@[expose] public section
/-! Glue the three joint changes on one common emitted hidden/public law:
selection within good prefixes, latent guard removal, then the actual
orbit offset after restoring the rooted original physical graph. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z X O : Type} [Fintype Z] [Fintype X] [Fintype O]

theorem lawL1_triangle (p q r : Probe.Law X) :
    posteriorL1 p r ≤ posteriorL1 p q + posteriorL1 q r := by
  unfold posteriorL1
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => abs_sub_le (p.w i) (q.w i) (r.w i))

theorem lawL1_under_emission (p q : Probe.Law X) (K : X → Probe.Law O) :
    posteriorL1 (SATGraph.mix p K) (SATGraph.mix q K) ≤ posteriorL1 p q := by
  apply l1_of_bounded_tests
  intro F hF
  rw [SATGraph.avg_mix,SATGraph.avg_mix]
  unfold avg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  have fb : |avg (K x) F| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ hF).trans_eq (avg_const _ 1))
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left fb (abs_nonneg _)).trans_eq (mul_one _)

theorem lawL1_same_prefix (q : Probe.Law Z) (K L : Z → Probe.Law X) :
    posteriorL1 (SATGraph.mix q K) (SATGraph.mix q L) ≤
      avg q (fun z => posteriorL1 (K z) (L z)) := by
  apply l1_of_bounded_tests
  intro F hf
  rw [SATGraph.avg_mix,SATGraph.avg_mix]
  refine (abs_avg_sub _ _ _).trans ?_
  apply Probe.mono
  intro z
  unfold avg posteriorL1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans_eq (mul_one _)

theorem kept_bad_mass_zero (q : Probe.Law Z) (G : Z → Prop)
    (hG : 0 < prob q (keep G)) :
    avg (after q (keep G)) (fun x => if G x then (0:ℝ) else 1) = 0 := by
  apply mul_left_cancel₀ hG.ne'
  rw [bayes,mul_zero,← avg_const q 0]
  apply congrArg (avg q)
  funext x
  by_cases h : G x <;> simp [keep,h]

/-- This finite bridge pays no inverse rare root factor for the latent
stock guard. The supplied last comparison is on the same emitted joint
law (e.g. `actual_cut_joint_orbit`), not on a visible marginal. -/
theorem rooted_guard_emitted_splice (q : Probe.Law Z) (K : Z → Probe.Law X)
    (G : Z → Prop) (H Out : Z → X → Prop) (emit : Z × X → Probe.Law O)
    (target : Probe.Law O) {c ε τ offset : ℝ}
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hG : 0 < prob q (keep G)) (hsmall : ε+(1+ε)*τ ≤ 1/2)
    (hroot : ∀ z, G z → |prob (K z) (keep (H z)) - c| ≤ c*ε)
    (hout : ∀ z, G z → 1-prob (after (K z) (keep (H z))) (keep (Out z)) ≤ τ)
    (hoff : posteriorL1
      (SATGraph.mix (disintegration q (rootedGiven K (fun z x => H z x ∧ Out z x))) emit)
      target ≤ offset) :
    posteriorL1
      (SATGraph.mix (originalRooted (after q (keep G)) K (fun z x => H z x ∧ Out z x)) emit)
      target ≤ 4*(ε+(1+ε)*τ) + 2*bad q G + offset := by
  let K₁ := rootedGiven K (fun z x => H z x ∧ Out z x)
  let q₀ := after q (keep G)
  let E := ε+(1+ε)*τ
  have hzero := kept_bad_mass_zero q G hG
  have hpay : c*E + avg q₀ (fun z => if G z then (0:ℝ) else 1) ≤ c/2 := by
    rw [hzero,add_zero, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hsmall hc.1.le
  have r := rooted_joint_named_outward q₀ K H Out G hc hε hτ hroot hout hpay
  dsimp only at r
  rw [hzero,zero_div,add_zero] at r
  have p := drop_guard_after_root q G K₁
  have rootPaid := (lawL1_under_emission _ _ emit).trans r
  have guardPaid := (lawL1_under_emission _ _ emit).trans p
  have both := lawL1_triangle
    (SATGraph.mix (originalRooted q₀ K (fun z x => H z x ∧ Out z x)) emit)
    (SATGraph.mix (disintegration q₀ K₁) emit)
    (SATGraph.mix (disintegration q K₁) emit)
  exact (lawL1_triangle _ (SATGraph.mix (disintegration q K₁) emit) _).trans
    (add_le_add (both.trans (add_le_add rootPaid guardPaid)) hoff)

section ActualOrbit
open Response.SATGraph.Pairing Response.Observation
variable {A S J I : Type} [Fintype A] [Fintype S] [Fintype J] [Fintype I]
    {rev : A → A} (hrev : Function.Involutive rev)
    (w : Z → S → A) (u : Z → J → A) (v : Z → I → A)
    (stk : Z → Counts (RequestOrbit rev) → A → ℕ)
    (emit : (z : Z) → (c : Counts (RequestOrbit rev)) → After rev (w z) (u z) (stk z c) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)

/-- Under the actual prior of exterior and nominated word, average the
true same-physical-root offset estimate. The actual word determines the
orbit offset; it need not be independent of the other retained fields. -/
theorem averaged_actual_cut_orbit (q : Probe.Law Z) (p : Probe.Law A) (n : ℕ)
    (off : Z → List (RequestOrbit rev)) {p₀ : ℝ}
    (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) :
    posteriorL1
      (SATGraph.mix q (fun z =>
        SATGraph.mix (iid p (Fin (n + (off z).length))) (fun r =>
          cutLaw (v := v z) hrev (stk z) (emit z) (fallback z)
            (vector (List.ofFn (orbitOf rev ∘ r)) - vector (off z)))))
      (SATGraph.mix q (fun z =>
        SATGraph.mix (iid p (Fin n)) (fun r =>
          reattachedLaw hrev (stk z) (emit z) (fallback z)
            (vector (List.ofFn (orbitOf rev ∘ r)))))) ≤
      avg q (fun z => ((off z).length:ℝ) / Real.sqrt (((n:ℝ)+1)*p₀)) := by
  refine (lawL1_same_prefix q _ _).trans ?_
  exact Probe.mono q fun z => actual_cut_joint_orbit (v := v z) hrev
    (stk z) (emit z) (fallback z) p n (off z) hp hp₀
end ActualOrbit

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.rooted_guard_emitted_splice

#print axioms Response.ERLower.ReportFixed.averaged_actual_cut_orbit
