module

public import Response.ER.Iid
@[expose] public section

/-! A rare event that has a local positive witness pays both factors.
Replacing the witness coordinate is a fresh independent draw, while
the old defect is retained for the probability estimate. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

section Witness
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (μ : Probe.Law X)

def probOf {Y : Type} [Fintype Y] (ν : Probe.Law Y) (E : Y → Prop) : ℝ :=
  avg ν (fun x => if E x then 1 else 0)

theorem probOf_nonneg {Y : Type} [Fintype Y] (ν : Probe.Law Y) (E : Y → Prop) :
    0 ≤ probOf ν E := Probe.nonneg _ (by intro x; split <;> norm_num)

theorem markov_local (g : X → ℝ) (hg : ∀ x,0 ≤ g x) {r : ℝ} (hr : 0 < r) :
    probOf μ (fun x => r ≤ g x) ≤ avg μ g / r := by
  unfold probOf
  rw [div_eq_mul_inv,← scale_right]
  apply Probe.mono
  intro x
  split
  · rename_i h
    exact (le_div_iff₀ hr).mpr (by simpa [div_eq_mul_inv] using h)
  · exact mul_nonneg (hg x) (inv_nonneg.mpr hr.le)

theorem replace_independence (i : I) (f : (I → X) → ℝ) (g : X → ℝ) :
    avg (iid μ I) (fun a =>
      avg μ (fun x => g (a i)*f (Function.update a i x))) =
        avg μ g * avg (iid μ I) f := by
  conv_lhs => rw [refresh μ i]
  simp only [Function.update_self, Function.update_idem, Probe.scale]
  have h : avg (iid μ I) (fun a => avg μ (fun x => f (Function.update a i x))) =
      avg (iid μ I) f := by
    rw [Probe.swap (iid μ I) μ,← refresh μ i]
  rw [h,Probe.scale_right]

theorem rare_local_witness (E Eplus : (I → X) → Prop) (H : X → Prop)
    (hw : ∀ a, E a → ∃ i, H (a i))
    (hrep : ∀ a i x, E a → H (a i) → Eplus (Function.update a i x)) :
    probOf (iid μ I) E ≤ (Fintype.card I:ℝ)*probOf μ H*probOf (iid μ I) Eplus := by
  unfold probOf
  have h (a : I → X) : (if E a then (1:ℝ) else 0) ≤
      ∑ i, avg μ (fun x => (if H (a i) then (1:ℝ) else 0) *
        (if Eplus (Function.update a i x) then (1:ℝ) else 0)) := by
    let f := fun i => avg μ (fun x => (if H (a i) then (1:ℝ) else 0) *
        (if Eplus (Function.update a i x) then (1:ℝ) else 0))
    have hf (i) : 0 ≤ f i := Probe.nonneg _ (by intro x; split_ifs <;> norm_num)
    by_cases he : E a
    · obtain ⟨i,hi⟩ := hw a he
      have h1 : f i = 1 := by unfold f; simp [hi,hrep a i _ he hi]
      calc
        _ = f i := by rw [ite_eq_left he,h1]
        _ ≤ ∑ j,f j := single_le_sum (fun j _ => hf j) (mem_univ i)
        _ = _ := rfl
    · rw [ite_eq_right he]
      exact sum_nonneg (fun i _ => hf i)
  calc
    _ ≤ avg (iid μ I) (fun a => ∑ i,avg μ (fun x =>
      (if H (a i) then (1:ℝ) else 0)*(if Eplus (Function.update a i x) then (1:ℝ) else 0))) :=
      Probe.mono _ h
    _ = _ := by
      have e (f : I → (I → X) → ℝ) :
          avg (iid μ I) (fun a => ∑ i,f i a) = ∑ i,avg (iid μ I) (f i) := by
        unfold avg
        simp only [mul_sum]
        exact sum_comm
      rw [e]
      calc
        _ = ∑ _ : I, avg μ (fun x => if H x then (1:ℝ) else 0) *
            avg (iid μ I) (fun a => if Eplus a then (1:ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact replace_independence μ i
            (fun a => if Eplus a then (1:ℝ) else 0) (fun x => if H x then (1:ℝ) else 0)
        _ = _ := by simp [mul_assoc]

/-- Compare a small-probability bad event to its relaxed *same
experiment* after resampling one witness; the local defect expectation
is a factor, not an additive error. -/
theorem rare_defect_witness (E Eplus : (I → X) → Prop) (g : X → ℝ)
    (hg : ∀ x,0 ≤ g x) {r : ℝ} (hr : 0 < r)
    (hw : ∀ a, E a → ∃ i, r ≤ g (a i))
    (hrep : ∀ a i x, E a → r ≤ g (a i) → Eplus (Function.update a i x)) :
    probOf (iid μ I) E ≤ (Fintype.card I:ℝ)*(avg μ g/r)*probOf (iid μ I) Eplus := by
  refine (rare_local_witness μ E Eplus (fun x => r ≤ g x) hw hrep).trans ?_
  gcongr
  · exact probOf_nonneg _ _
  · exact markov_local μ g hg hr
end Witness

end Response.ERLower

#print axioms Response.ERLower.rare_defect_witness
