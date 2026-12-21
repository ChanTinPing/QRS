module

public import Response.SAT.Hankel
public import Response.SAT.Modes
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Reflection
variable {ι : Type} {H : ℝ → ι → ι → ℝ} {n : ℕ}

structure Fits (H : ℝ → ι → ι → ℝ) (n : ℕ) (p : Modes ι) : Prop where
  left : ∀ a, p.value 0 a a ≤ H 0 a a
  right : ∀ a, p.value 1 a a ≤ H 1 a a
  inner : ∀ j : ℕ, 0 < j → j < n →
    ∀ a b, p.value (j/(n:ℝ)) a b = H (j/(n:ℝ)) a b

theorem Hankel.fit [Fintype ι] (hh : Hankel H) (hn : 0 < n) :
    ∃ p, Fits H n p := by
  obtain ⟨m,q,u,hq,hl,hr⟩ := hh.mesh hn
  let p : Modes ι := ⟨m,fun l => n * log (q l),fun l a => if q l = 0 then 0 else u l a⟩
  have he (j : ℕ) (hj : 0 < j) (a b) :
      p.value (j/(n:ℝ)) a b = ∑ l, (q l)^j * (u l a*u l b) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold Modes.value
    apply Finset.sum_congr rfl
    intro l _
    change exp (j/(n:ℝ)*(n*log (q l))) *
      ((if q l = 0 then 0 else u l a)*(if q l = 0 then 0 else u l b)) = _
    rcases (hq l).eq_or_lt with h|h
    · simp [← h,zero_pow hj.ne']
    simp only [h.ne',ite_false]
    rw [← mul_assoc (j/(n:ℝ)) (n:ℝ),div_mul_cancel₀ _ hn'.ne',
      exp_natCast_mul,exp_log h]
  refine ⟨p,?_,?_,fun j hj hj' a b => (he j hj a b).trans (hl j hj' a b).symm⟩
  · intro a
    have h := hl 0 hn a a
    simp only [Nat.cast_zero,zero_div,pow_zero,one_mul] at h
    rw [h]
    unfold Modes.value
    apply Finset.sum_le_sum
    intro l _
    change exp (0*(n*log (q l))) *
      ((if q l = 0 then 0 else u l a)*(if q l = 0 then 0 else u l a)) ≤ _
    simp only [zero_mul,exp_zero,one_mul]
    split
    · simpa using mul_self_nonneg (u l a)
    exact le_rfl
  intro a
  have h := he n hn a a
  rw [div_self (by positivity : (n:ℝ) ≠ 0)] at h
  exact h.trans_le (hr a)
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Hankel.fit
