module

public import Response.Regular.MeshChart
public import Response.Regular.MeshRiemann
@[expose] public section

open Real Finset Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

omit [Fintype X] [Fintype A] in
theorem counts (x : X) (a : A × A) :
    (letterCounts f x a:ℝ) = siteCount f a.1 a.2 x := by
  simp only [letterCounts,Response.ER.Profile.hist_sum,siteCount,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Prod.mk.eta]

include B g in
theorem centred (sym : ∀ a b, H a b = H b a) (i : Option (Dir H)) :
    lift B.E.symm.toLinearMap p (.inr i) = if i = none then 1 else 0 := by
  rw [right]
  cases i with
  | none => simp [column,g.norm]
  | some i =>
    let a := edge H i
    have e (x) : (column f (edge H) (some i) x:ℝ) * p x =
        p x * siteCount f a.1 a.2 x - p x * siteCount f a.2 a.1 x := by
      simp only [column,portDiff,Int.cast_sub,Int.cast_natCast,counts,Prod.fst_swap,Prod.snd_swap,a]
      ring
    simp only [e,sum_sub_distrib,table_entry g.law,sym a.1 a.2,sub_self,reduceCtorEq,↓reduceIte]

def origin (p : X → ℝ) (N : ℕ) (i : Fin r) :=
  √(N:ℝ) * lift B.E.symm.toLinearMap p (.inl i)

def place (N : ℕ) (j : Fin r → ℤ) := B.E (Sum.elim j (Pi.single none (N:ℤ)))

def tangent (x : Fin r → ℝ) := lift B.E.toLinearMap (Sum.elim x 0)

include B g in
theorem offset (sym : ∀ a b, H a b = H b a) (N : ℕ) (j : Fin r → ℤ) :
    (fun x => (B.place N j x:ℝ) * (√(N:ℝ))⁻¹ - √(N:ℝ)*p x) =
    B.tangent (point (√(N:ℝ))⁻¹ (B.origin p N) j) := by
  let u := lift B.E.symm.toLinearMap p
  let v : Idx r H → ℤ := Sum.elim j (Pi.single none (N:ℤ))
  have e : Sum.elim (point (√(N:ℝ))⁻¹ (B.origin p N) j) (0 : Option (Dir H) → ℝ) =
      (√(N:ℝ))⁻¹ • (fun i => (v i:ℝ)) - √(N:ℝ) • u := by
    funext a
    cases a with
    | inl i => simp [point,origin,u,v,mul_comm]
    | inr i =>
      simp only [u,v,centred B g sym,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Sum.elim_inr,
        Pi.zero_apply,Pi.single_apply,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
      split
      · by_cases h : N = 0
        · simp [h]
        have z : 0 < √(N:ℝ) := by positivity
        field_simp
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
      · ring
  rw [tangent,e,map_sub,map_smul,map_smul,integer]
  have h : lift B.E.toLinearMap u = p := cancel B.E.symm p
  rw [h]
  funext x
  simp [place,v,mul_comm]

end Response.Regular.Mesh.Chart
