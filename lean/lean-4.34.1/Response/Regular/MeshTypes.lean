module

public import Response.Regular.MeshOffset
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def coords (t : X → ℕ) (i : Fin r) := B.E.symm (fun x => (t x:ℤ)) (.inl i)

def multiplicity (N : ℕ) (j : Fin r → ℤ) := fun x => (B.place N j x).toNat

def admissible (f : X → Fin (n+1) → A × A) (N : ℕ) (t : X → ℕ) :=
  (∑ x, t x = N) ∧ ∀ a, joinedCounts f t a = joinedCounts f t a.swap

theorem balance_total (t : X → ℕ) :
    balance f (edge H) (fun x => (t x:ℤ)) none = (∑ x, t x:ℕ) := by
  simp [balance,Matrix.mulVec,dotProduct,column]

theorem balance_eq (t : X → ℕ) (i : Dir H) :
    balance f (edge H) (fun x => (t x:ℤ)) (some i) = 0 ↔
      joinedCounts f t (edge H i) = joinedCounts f t (edge H i).swap := by
  simp only [balance,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    column,portDiff,sub_mul,sum_sub_distrib,sub_eq_zero,joinedCounts]
  rw [← Int.natCast_inj,Nat.cast_sum,Nat.cast_sum]
  simp [mul_comm]

theorem recover {N : ℕ} (t : X → ℕ) (ok : admissible f N t) :
    B.place N (B.coords t) = fun x => (t x:ℤ) := by
  apply B.E.symm.injective
  rw [place,B.E.symm_apply_apply]
  funext i
  cases i with
  | inl => rfl
  | inr i =>
    rw [B.law]
    cases i with
    | none => rw [balance_total,ok.1]; simp
    | some i => simp [((balance_eq (H:=H) (f:=f) t i).mpr (ok.2 _))]

theorem invert {N : ℕ} (t : X → ℕ) (ok : admissible f N t) :
    B.multiplicity N (B.coords t) = t := by
  funext x
  rw [multiplicity,B.recover t ok,Int.toNat_natCast]

include g in
theorem realize {N : ℕ} {j : Fin r → ℤ} (sym : ∀ a b, H a b = H b a)
    (pos : ∀ x, 0 ≤ B.place N j x) :
    admissible f N (B.multiplicity N j) ∧ B.coords (B.multiplicity N j) = j := by
  let t := B.multiplicity N j
  have e : (fun x => (t x:ℤ)) = B.place N j := funext fun x => Int.toNat_of_nonneg (pos x)
  have w : B.E.symm (fun x => (t x:ℤ)) = Sum.elim j (Pi.single none (N:ℤ)) := by
    rw [e,place,B.E.symm_apply_apply]
  refine ⟨⟨?_,reversal g sym _ ?_⟩,?_⟩
  · have a := congrFun w (.inr none)
    rw [B.law,balance_total] at a
    simp only [Sum.elim_inr,Pi.single_eq_same] at a
    exact_mod_cast a
  · intro i
    have a := congrFun w (.inr (some i))
    rw [B.law] at a
    exact (balance_eq _ _).mp (by simpa [t] using a)
  · funext i
    exact congrFun w (.inl i)

end Response.Regular.Mesh.Chart
