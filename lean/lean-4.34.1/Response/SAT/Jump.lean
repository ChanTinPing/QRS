module

public import Response.SAT.Spectral
@[expose] public section
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Response.SAT.Reflection

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On equal-time tests the shift eigenvalues occur only through their squares. -/
theorem jump {n : ℕ} (v : ℕ → ι → E)
    (hs : ∀ i < n, ∀ j < n, ∀ a b, ⟪v (i+1) a,v j b⟫ = ⟪v i a,v (j+1) b⟫) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (u : Fin m → ι → ℝ), (∀ l, 0 ≤ q l) ∧
      (∀ j < n, ∀ a b, ⟪v j a,v j b⟫ = ∑ l, (q l)^j * (u l a*u l b)) ∧
      (∀ a, ∑ l, (q l)^n * (u l a*u l a) ≤ ⟪v n a,v n a⟫) := by
  obtain ⟨m,r,c,hc,hp,hb⟩ := compress
    (fun p : Fin n × ι => v p.1 p.2) (fun p => v (p.1.val+1) p.2)
    (fun p t => hs _ p.1.isLt _ t.1.isLt p.2 t.2)
  have he (l) (a) (j : ℕ) (hj : j ≤ n) : c l (v j a) = (r l)^j * c l (v 0 a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hc l (⟨j,hj⟩,a)
      change c l (v (j+1) a) = r l*c l (v j a) at h
      rw [h,ih (by omega),pow_succ]
      ring
  refine ⟨m,fun l => (r l)^2,fun l a => c l (v 0 a),fun l => sq_nonneg _,?_,?_⟩
  · intro j hj a b
    apply (hp (⟨j,hj⟩,a) (v j b)).symm.trans
    apply Finset.sum_congr rfl
    intro l _
    change c l (v j a)*c l (v j b) = _
    rw [he l a j hj.le,he l b j hj.le,← pow_mul,mul_comm 2 j,pow_mul]
    ring
  intro a
  refine le_trans (le_of_eq ?_) (hb (v n a))
  apply Finset.sum_congr rfl
  intro l _
  rw [he l a n le_rfl,← pow_mul,mul_comm 2 n,pow_mul]
  ring
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.jump
