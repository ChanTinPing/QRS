module

public import Response.SATModel.Smoothing
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open Refine
variable {P R : Law} {u : ℝ}

def fees (l : ℕ) : ℝ :=
  if l = 0 then 0 else 0.00000000000032 + l*0.000000000000002

theorem fees_up (l : ℕ) : fees l ≤ fees (l+1) := by
  simp only [fees,Nat.succ_ne_zero,ite_false,Nat.cast_succ]
  split <;> linarith only [Nat.cast_nonneg (α:=ℝ) l]

theorem fees_pulse (l n : ℕ) (hl : 59*2^l-8 ≤ n) :
    epsilon n ≤ (fees (l+1)-fees l)/2 := by
  cases l with
  | zero =>
    unfold epsilon;split <;> norm_num [fees]
  | succ l =>
    have h1 : 2 ≤ 2^(l+1) := by
      exact Nat.le_self_pow (by omega) _
    rw [epsilon,ite_eq_right (by omega)]
    simp only [fees,Nat.succ_ne_zero,ite_false,Nat.cast_succ]
    linarith

theorem subbands (hu : 0 ≤ u) (l m : ℕ)
    (hc : ∀ k, k < 128 → |hit P (m*2^l*k) - hit R (m*2^l*k)| ≤ u) :
    ∃ E D, Stable (fun k => hit P (m*k) - hit R (m*k))
      (59*2^l-8) (119*2^l+8) E D ∧ E+D ≤ 3*u+fees l := by
  induction l generalizing m with
  | zero =>
    norm_num only [pow_zero,mul_one] at hc ⊢
    refine ⟨u,2*u,⟨by positivity,?_,?_⟩,by simp [fees];linarith⟩
    · exact fun k _ h' => hc _ (by omega)
    · intro k _ h'
      exact (abs_sub _ _).trans ((add_le_add (hc (k+1) (by omega))
        (hc k (by omega))).trans_eq (by ring))
  | succ l ih =>
    obtain ⟨E,D,hs,he⟩ := ih (m*2) (by
      rw [pow_succ',←mul_assoc] at hc;exact hc)
    let δ := (fees (l+1)-fees l)/2
    let v (k : ℕ) := hit P (m*k) - hit R (m*k)
    have hp : 0 < 2^l := by positivity
    have ht : Stable v (59*2^(l+1)-8) (119*2^(l+1)+8)
        (E+D/4+δ) (3*D/4+δ) := by
      apply hs.advance (div_nonneg (sub_nonneg.mpr (fees_up l)) (by norm_num))
      · intro i;unfold v;rw [mul_assoc]
      · intro n h _
        have hh := difference P R m n (by omega)
        simpa only [mul_assoc,v] using hh.trans (fees_pulse l n h)
      · rw [pow_succ];omega
      · rw [pow_succ];omega
    exact ⟨_,_,ht,by unfold δ;linarith only [he]⟩

/-- Reconstruct consecutive moments from the same 127 queries per octave.
No smoothness, density or support restriction is imposed on either law. -/
theorem repeated_cover (hu : 0 ≤ u) (l : ℕ)
    (hc : ∀ t ≤ l, ∀ k, k < 128 → |hit P (2^t*k)-hit R (2^t*k)| ≤ u)
    (j : ℕ) (hj : j ≤ 119*2^l+8) :
    |hit P j-hit R j| ≤ 3*u + fees l := by
  induction l with
  | zero =>
    have he := hc 0 le_rfl j (by norm_num at hj;omega)
    rw [pow_zero,one_mul] at he
    exact he.trans (by norm_num [fees];linarith)
  | succ l ih =>
    by_cases hi : j ≤ 119*2^l+8
    · exact (ih (fun t h => hc t (h.trans (by omega))) hi).trans
        (add_le_add le_rfl (fees_up l))
    obtain ⟨E,D,hs,he⟩ := subbands (P:=P) (R:=R) hu (l+1) 1
      (by rw [one_mul];exact hc _ le_rfl)
    have hj' : 59*2^(l+1)-8 ≤ j := by rw [pow_succ];omega
    have h := hs.level j hj' hj
    simp only [one_mul] at h
    exact h.trans ((le_add_of_nonneg_right hs.nn).trans he)

theorem full_residual (j : ℕ) (hj : j ≤ 65536) :
    |hit (warning (updateLaw surrogate)) j - hit trial j| ≤ 0.00000000000754 := by
  refine (repeated_cover (u := 0.0000000000024) (P:=warning (updateLaw surrogate)) (R:=trial)
    (by norm_num) 10 (fun _ ht _ hk => sampled ht hk) j
    (hj.trans (by decide))).trans ?_
  norm_num [fees]

#print axioms repeated_cover
#print axioms full_residual
end Response.SATModel.Field.Mesh
