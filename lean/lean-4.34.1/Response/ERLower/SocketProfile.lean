module

public import Response.Regular.Classify
@[expose] public section

open Finset Real Response.ER Response.ER.Profile Response.Regular
noncomputable section

namespace Response.ERLower

variable {V S D A : Type} [Fintype V] [Fintype S] [Fintype D] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq D] [DecidableEq A]

omit [Fintype D] [DecidableEq V] in
/-- Degree-by-letter histograms marginalize to the actual number of vertices in that degree. -/
theorem joint_total (g : V → D) (a : V → A) (i : D) :
    ∑ b, histogram (fun v => (g v, a v)) (i,b) = histogram g i := by
  simp only [hist_sum, Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : g v = i <;> simp [h]

/-- The degreewise law of a finite assignment, with an arbitrary law on unused degrees. -/
def vertexLine (g : V → D) (a : V → A) (base : Probe.Law A) (i : D) : Probe.Law A :=
  if hi : histogram g i = 0 then base else
    { w := fun b => (histogram (fun v => (g v,a v)) (i,b) : ℝ) / histogram g i
      nonneg := fun _ => by positivity
      total := by
        rw [← sum_div, ← Nat.cast_sum, joint_total, div_self (Nat.cast_ne_zero.mpr hi)] }

omit [Fintype D] [DecidableEq V] in
theorem vertexLine_joint (g : V → D) (a : V → A) (base : Probe.Law A) :
    Joint g a (vertexLine g a base) := by
  intro i b
  by_cases h : histogram g i = 0
  · have hm : histogram (fun v => (g v,a v)) (i,b) ≤ histogram g i := by
      rw [← joint_total g a i]
      exact single_le_sum (f := fun z => histogram (fun v => (g v,a v)) (i,z))
        (fun _ _ => Nat.zero_le _) (mem_univ b)
    have hz : histogram (fun v => (g v,a v)) (i,b) = 0 := by omega
    simp [h,hz]
  · have hh : (histogram g i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    simp only [vertexLine, dite_eq_right h]
    field_simp

omit [DecidableEq S] in
/-- Exact size-bias readout of every letter on the prescribed list of real sockets. -/
theorem socket_histogram (g : V → D) (deg : D → ℕ) (v : S → V)
    (hd : histogram v = deg ∘ g) (a : V → A) (q : D → Probe.Law A)
    (hq : Joint g a q) (b : A) :
    (histogram (a ∘ v) b : ℝ) = ∑ i, (deg i : ℝ) * histogram g i * (q i).w b := by
  let f : D × A → ℝ := fun p => if p.2 = b then deg p.1 else 0
  calc
    (histogram (a ∘ v) b : ℝ) = ∑ x : S, if a (v x) = b then (1 : ℝ) else 0 := by
      simp only [hist_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Function.comp_apply]
    _ = ∑ x : V, (histogram v x : ℝ) * (if a x = b then (1 : ℝ) else 0) :=
      by_groups v (fun x => if a x = b then (1 : ℝ) else 0)
    _ = ∑ x : V, f (g x,a x) := by
      apply sum_congr rfl
      intro x _
      rw [hd]
      by_cases hx : a x = b <;> simp [f,hx]
    _ = ∑ p : D × A, (histogram (fun x => (g x,a x)) p : ℝ) * f p :=
      by_groups (fun x => (g x,a x)) f
    _ = ∑ i, (deg i : ℝ) * histogram g i * (q i).w b := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      simp only [f,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
      rw [hq i b]
      ring

omit [DecidableEq S] in
/-- A joint vertex histogram determines both the degreewise likelihood and the
actual socket law in a fixed degree sequence; no independent endpoint hypothesis. -/
theorem same_joint_same_socket (g : V → D) (deg : D → ℕ) (v : S → V)
    (hd : histogram v = deg ∘ g) (a a' : V → A) (base : Probe.Law A)
    (he : histogram (fun x => (g x,a x)) = histogram (fun x => (g x,a' x))) :
    Joint g a' (vertexLine g a base) ∧ histogram (a ∘ v) = histogram (a' ∘ v) := by
  have h := vertexLine_joint g a base
  have h' : Joint g a' (vertexLine g a base) := by
    intro i b
    rw [← he]
    exact h i b
  refine ⟨h',funext fun b => ?_⟩
  have hs := (socket_histogram g deg v hd a _ h b).trans
    (socket_histogram g deg v hd a' _ h' b).symm
  exact_mod_cast hs

omit [DecidableEq V] in
/-- Group all ordinary extension pairs by the *whole* joint vertex histogram. -/
theorem joint_histogram_sum {I C : Type} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C]
    (g : V → D) (v : I × Bool → V) (s : Finset (V → C × C)) (r : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ s, pairCount v (s.filter (fun a' =>
      histogram (fun x => (g x,a' x)) = histogram (fun x => (g x,a x)))) r ≤ B) :
    pairCount v s r ≤ ((Fintype.card V : ℝ) + 1)^Fintype.card (D × (C × C)) * B := by
  have hs (u : Finset (V → C × C)) :
      pairCount v u r = ∑ a ∈ u, shuffled (a ∘ v) (budget clash r) := by
    unfold pairCount shuffled
    rw [sum_comm,sum_div]
    rfl
  rw [hs]
  apply histogram_sum s (fun a x => (g x,a x))
    (fun a => shuffled (a ∘ v) (budget clash r)) hB
  intro a ha
  rw [← hs]
  exact h a ha

end Response.ERLower

#print axioms Response.ERLower.socket_histogram
#print axioms Response.ERLower.same_joint_same_socket
#print axioms Response.ERLower.joint_histogram_sum
