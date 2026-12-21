module

public import Response.ERLower.SoftWindow
public import Response.ER.ProbeLaw
@[expose] public section

/-! Exact missing-set readout at a valid vertex. The edge inequality is
a two-endpoint union bound after the actual compatibility tilt is paid;
it does not assert independence of graph posterior replicas. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

def validAtom {k : ℕ} (a s : State k) : ℝ :=
  if s=a then live s else 0

theorem validAtom_payoff {k : ℕ} (f : State k → ℝ) (s : State k) :
    ∑ a, f a * validAtom a s = live s * f s := by
  simp [validAtom,mul_ite,mul_comm]

theorem z_pos_list {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) : 0 < Z k us := by
  have h : 0 < vOne k us := mul_pos (by
    exact_mod_cast (show 0 < k by omega)) (avoiding_bounds hk us hu).1
  exact (div_pos h (by positivity)).trans_le (z_fraction hk us hu)

def conditionalMissing {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) : Probe.Law (State k) where
  w a := eval us (validAtom a) / Z k us
  nonneg a := by
    apply div_nonneg _ (z_pos_list hk us hu).le
    rw [← normalize hk us 0]
    exact eval_mono _ hu _ _ (fun s => by simp only [validAtom,live]; split_ifs <;> norm_num)
  total := by
    rw [← sum_div, ← sum_eval hk]
    have h (s : State k) : (∑ a,validAtom a s)=live s := by simpa using validAtom_payoff (fun _ => 1) s
    simp_rw [h]
    change Z k us / Z k us = 1
    exact div_self (z_pos_list hk us hu).ne'

theorem conditionalMissing_read {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) (f : State k → ℝ) :
    avg (conditionalMissing hk us hu) f = eval us (fun s => live s * f s) / Z k us := by
  unfold avg conditionalMissing
  have h (a : State k) : (eval us (validAtom a) / Z k us)*f a =
      eval us (fun s => f a * validAtom a s) / Z k us := by
    rw [eval_scale]
    ring
  simp_rw [h]
  rw [← sum_div,← sum_eval hk]
  simp_rw [validAtom_payoff]

theorem conditionalMissing_soft {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    avg (conditionalMissing hk us hu) many = beta k us := by
  rw [conditionalMissing_read]
  have h (s : State k) : live s * many s = many s := by
    unfold live many
    split_ifs <;> (try omega) <;> norm_num
  simp_rw [h]
  rfl

theorem conditionalMissing_pair {k : ℕ} (hk : 2 ≤ k) (us : List ℝ)
    (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) {a b : Fin k} (hab : a≠b) :
    avg (conditionalMissing hk us hu) (missed ({a,b} : State k)) = avoiding k 2 us / Z k us := by
  rw [conditionalMissing_read]
  have h (s : State k) : live s * missed ({a,b} : State k) s = missed ({a,b} : State k) s := by
    unfold live missed
    by_cases h₁ : s.card=0
    · have hh : ¬ ({a,b}:State k) ⊆ s := by simp [card_eq_zero.mp h₁]
      simp [h₁,hh]
    · simp [h₁]
  simp_rw [h]
  rw [all_missed hk]
  simp [hab]

def linked {k : ℕ} (s t : State k) : Prop :=
  2 ≤ s.card ∧ 2 ≤ t.card ∧ (s ∩ t).Nonempty

def presentPair {k : ℕ} (a b : Fin k) (s : State k) : ℝ :=
  if a=b then 0 else missed ({a,b}:State k) s

theorem presentPair_nonneg {k : ℕ} (a b : Fin k) (s : State k) :
    0 ≤ presentPair a b s := by unfold presentPair missed; split_ifs <;> norm_num

theorem linked_union {k : ℕ} (s t : State k) :
    (if linked s t then (1:ℝ) else 0) ≤
      ∑ a,∑ b,∑ c, presentPair a b s * presentPair a c t := by
  have h (a b c : Fin k) : 0 ≤ presentPair a b s * presentPair a c t :=
    mul_nonneg (presentPair_nonneg a b s) (presentPair_nonneg a c t)
  split
  · rename_i hst
    obtain ⟨hs,ht,a,ha⟩ := hst
    have has := (mem_inter.mp ha).1
    have hat := (mem_inter.mp ha).2
    have sb : (s.erase a).Nonempty := by rw [← card_pos,card_erase_of_mem has]; omega
    have tc : (t.erase a).Nonempty := by rw [← card_pos,card_erase_of_mem hat]; omega
    obtain ⟨b,hb⟩ := sb
    obtain ⟨c,hc⟩ := tc
    have hb' := mem_erase.mp hb
    have hc' := mem_erase.mp hc
    have e : presentPair a b s * presentPair a c t = 1 := by
      simp [presentPair,Ne.symm hb'.1,Ne.symm hc'.1,missed,has,hat,hb'.2,hc'.2,insert_subset_iff]
    calc
      _ = _ := e.symm
      _ ≤ ∑ u,presentPair a b s * presentPair a u t :=
        single_le_sum (fun u _ => h a b u) (mem_univ c)
      _ ≤ ∑ v,∑ u,presentPair a v s * presentPair a u t :=
        single_le_sum (fun v _ => sum_nonneg (fun u _ => h a v u)) (mem_univ b)
      _ ≤ _ := single_le_sum (fun x _ => sum_nonneg (fun v _ =>
                sum_nonneg (fun u _ => h x v u))) (mem_univ a)
  · exact sum_nonneg (fun a _ => sum_nonneg (fun b _ => sum_nonneg (fun c _ => h a b c)))

theorem avg_finite_sum {X I : Type} [Fintype X] [Fintype I]
    (μ : Probe.Law X) (f : I → X → ℝ) :
    avg μ (fun a => ∑ i,f i a) = ∑ i,avg μ (f i) := by
  unfold avg
  simp only [mul_sum]
  exact sum_comm

/-- This is the pair-bound for two independent exterior words after
averaging their bare fields. Multiply by a separate, path-specific upper
bound on their actual joint normalization if used in a glued tree. -/
theorem linked_pair_bound {k : ℕ} (μ ν : Probe.Law (State k)) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hμ : ∀ a b, a≠b → avg μ (presentPair a b) ≤ A)
    (hν : ∀ a b, a≠b → avg ν (presentPair a b) ≤ B) :
    avg μ (fun s => avg ν (fun t => if linked s t then (1:ℝ) else 0)) ≤
      (k:ℝ)^3*A*B := by
  have hh (a b : Fin k) (m : Probe.Law (State k)) (T : ℝ) (hT : 0 ≤ T)
      (hm : ∀ a b, a≠b → avg m (presentPair a b) ≤ T) :
      avg m (presentPair a b) ≤ T := by
    by_cases h : a=b
    · rw [show presentPair a b = (fun _ => (0:ℝ)) by funext u; simp [presentPair,h],avg_const]
      exact hT
    · exact hm a b h
  calc
    _ ≤ avg μ (fun s => avg ν (fun t =>
        ∑ a,∑ b,∑ c, presentPair a b s * presentPair a c t)) :=
      Probe.mono μ (fun s => Probe.mono ν (linked_union s))
    _ = ∑ a,∑ b,∑ c,avg μ (presentPair a b)*avg ν (presentPair a c) := by
      simp_rw [avg_finite_sum,Probe.scale,Probe.scale_right]
    _ ≤ ∑ _ : Fin k,∑ _ : Fin k,∑ _ : Fin k,A*B := by
      refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => sum_le_sum (fun c _ => ?_)))
      exact mul_le_mul (hh a b μ A hA hμ) (hh a c ν B hB hν)
        (Probe.nonneg ν (presentPair_nonneg a c)) hA
    _ = _ := by simp; ring

end Response.ERLower

#print axioms Response.ERLower.conditionalMissing_pair
#print axioms Response.ERLower.linked_pair_bound
