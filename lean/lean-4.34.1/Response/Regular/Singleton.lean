module

public import Response.Regular.Move
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C Ω : Type*} [DecidableEq C] [Fintype Ω] {d : ℕ}

/-- Combined weighted second moment for all four displacements.
No third factorial moment or cut at four singleton colours. -/
theorem singleton_moment (p q : Ω → ℝ) (a : Ω → Option C × Option C)
    (J : Ω → Fin d → Bool × Bool) {L u M N : ℝ}
    (hl : 2 ≤ L) (hd : 0 < (d:ℝ)) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (h₁ : ∀ j, (∑ i, (p i+q i) * (if (a i).1 = j then 1 else 0)) ≤ u)
    (h₂ : ∀ j, (∑ i, (p i+q i) * (if (a i).2 = j then 1 else 0)) ≤ u) :
    let X := fun i => changes (J i) Prod.fst
    let Y := fun i => changes (J i) Prod.snd
    (∑ i, p i*(X i+Y i)) ≤ 2*M →
    (∑ i, q i*(X i*Y i)) ≤ M^2 →
    (∑ i, p i*pairFactorial (X i) (Y i)) ≤ 2*N →
    (∑ i, q i*pairFactorial (X i) (Y i)) ≤ 2*N →
    ∀ b, (∑ i, clipWeight L (p i) (q i) (near (a i) b)*(move (a i) b (J i))^2) ≤
      (8*(2*u+4*N) + 2/L*(N+M) + 4*exp L*M^2) / (d:ℝ)^2 := by
  intro X Y first pair fact fact' b
  have sl := near_slice (fun i => p i+q i) a b (fun i => add_nonneg (hp i) (hq i).le)
    (h₁ _) (h₂ _)
  exact clip_sum p q X Y (fun i => move (a i) b (J i)) (fun i => near (a i) b)
    hl hd hp hq (fun i => (change_nonneg (J i) _).1) (fun i => (change_nonneg (J i) _).1)
    (fun i => add_nonneg (change_nonneg (J i) _).2 (change_nonneg (J i) _).2)
    (fun i => move_bound (a i) b (J i) hd) sl first pair fact fact'

variable [Fintype C]

theorem singleton_sparse (p q : Ω → ℝ) (a : Ω → Option C × Option C)
    (J : Ω → Fin d → Bool × Bool) {L u M N : ℝ}
    (hl : 2 ≤ L) (hd : 0 < (d:ℝ)) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hu : 0 ≤ u) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h₁ : ∀ j, (∑ i, (p i+q i) * (if (a i).1 = j then 1 else 0)) ≤ u)
    (h₂ : ∀ j, (∑ i, (p i+q i) * (if (a i).2 = j then 1 else 0)) ≤ u) :
    let X := fun i => changes (J i) Prod.fst
    let Y := fun i => changes (J i) Prod.snd
    (∑ i, p i*(X i+Y i)) ≤ 2*M →
    (∑ i, q i*(X i*Y i)) ≤ M^2 →
    (∑ i, p i*pairFactorial (X i) (Y i)) ≤ 2*N →
    (∑ i, q i*pairFactorial (X i) (Y i)) ≤ 2*N →
    (∑ b, (∑ i, (p i-q i)*move (a i) b (J i))^2) ≤
      ((8*(2*u+4*N) + 2/L*(N+M) + 4*exp L*M^2) / (d:ℝ)^2) *
        (4*∑ i, cost (p i) (q i)) := by
  intro X Y first pair fact fact'
  have g := singleton_moment p q a J hl hd hp hq h₁ h₂ first pair fact fact'
  have h : 0 < L := by linarith
  have k := sparse_test p q (fun b i => move (a i) b (J i))
    (fun b i => clipWeight L (p i) (q i) (near (a i) b))
    (fun i => Finset.univ.image (mask (a i))) hp hq
    (fun b i => (clip_dom hl (hp i) (hq i) _).1)
    (fun b i => (clip_dom hl (hp i) (hq i) _).2)
    (fun b i => (move_support (a i) b (J i)).2)
    (by positivity) g (fun i => (move_support (a i) (none,none) (J i)).1)
  norm_num at k
  exact k

end Response.Regular
