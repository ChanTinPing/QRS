module

-- Source-only: chronological product equals the recursive row sum with remembered label.
public import TrueFourCycleAdjacentOpenMarkedWord
public import TrueFourCycleEffectiveUnrestrictedWalkConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

def adjacentPositiveBlockWeight {k : ℕ} (A : Fin k→AdjacentOpenPositiveStep I)
    (u : I) (w : Fin k→I) : ℝ :=
  ∏ i : Fin k,(A i).weight ((Fin.cons (α:=fun _ : Fin (k+1)=>I) u w) i.castSucc) (w i)

theorem adjacent_positive_block_enum {k : ℕ} (A : Fin k→AdjacentOpenPositiveStep I)
    (G : I→ℝ) (u : I) :
    (∑ w : Fin k→I,adjacentPositiveBlockWeight A u w*G (effectiveWalkTarget u w)) =
      adjacentPositiveWord G (List.ofFn A) u := by
  induction k generalizing u with
  | zero => simp [adjacentPositiveBlockWeight,effectiveWalkTarget,adjacentPositiveWord]
  | succ k ih =>
    let F (w : Fin (k+1)→I) := adjacentPositiveBlockWeight A u w*G (effectiveWalkTarget u w)
    change (∑ w,F w)=_
    calc
      _ = ∑ y : I,∑ z : Fin k→I,F (Fin.cons y z) := by
        calc
          _ = ∑ p : I×(Fin k→I),F ((Fin.consEquiv (fun _ : Fin (k+1)=>I)) p) :=
            ((Fin.consEquiv (fun _ : Fin (k+1)=>I)).sum_comp F).symm
          _ = _ := Fintype.sum_prod_type _
      _ = ∑ y : I,(A 0).weight u y *
          (∑ z : Fin k→I,adjacentPositiveBlockWeight (fun j=>A j.succ) y z *
            G (effectiveWalkTarget y z)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        unfold F adjacentPositiveBlockWeight
        rw [Fin.prod_univ_succ,effective_target_cons]
        exact mul_assoc _ _ _
      _ = _ := by
        rw [List.ofFn_succ]
        simp only [adjacentPositiveWord,ih]

/-- A ends at the earlier chord label, B ends at the predecessor of
the marked arrival, and C follows it. Injectivity only supplies that
the predecessor differs from the earlier label. -/
theorem adjacent_open_chord_positive_blocks {p q r : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I)
    (B : Fin q→AdjacentOpenPositiveStep I)
    (M : AdjacentOpenPositiveStep I)
    (C : Fin r→AdjacentOpenPositiveStep I)
    (target : I→I→Prop) (z : I) {c : ℝ}
    (hc : 0≤c)
    (hM : ∀ x u,u≠x → (∑ y,if target x y then M.weight u y else 0)≤c) :
    let E (x : I) (u : I) (y : I) := if u≠x ∧ target x y then M.weight u y else 0
    (∑ a : Fin p→I, (let x := effectiveWalkTarget z a
      adjacentPositiveBlockWeight A z a *
      ∑ b : Fin q→I, (let u := effectiveWalkTarget x b
        adjacentPositiveBlockWeight B x b *
        ∑ y : I,E x u y*(∑ w : Fin r→I,adjacentPositiveBlockWeight C y w)))) ≤
      adjacentPositiveWordCap (List.ofFn A)*adjacentPositiveWordCap (List.ofFn B)*
        c*adjacentPositiveWordCap (List.ofFn C) := by
  intro E
  have hC (y : I) : (∑ w : Fin r→I,adjacentPositiveBlockWeight C y w) =
      adjacentPositiveWord (fun _=>1) (List.ofFn C) y := by
    simpa only [mul_one] using adjacent_positive_block_enum C (fun _=>1) y
  simp_rw [hC]
  let F (x u : I) := ∑ y : I,E x u y*adjacentPositiveWord (fun _=>1) (List.ofFn C) y
  change (∑ a : Fin p→I, adjacentPositiveBlockWeight A z a *
    (∑ b : Fin q→I, adjacentPositiveBlockWeight B (effectiveWalkTarget z a) b *
      F (effectiveWalkTarget z a) (effectiveWalkTarget (effectiveWalkTarget z a) b)))≤_
  simp_rw [adjacent_positive_block_enum B]
  rw [adjacent_positive_block_enum A (fun x=>adjacentPositiveWord (F x) (List.ofFn B) x) z]
  have h := adjacent_positive_later_landing_bound target (List.ofFn A)
    (List.ofFn B) M (List.ofFn C) z hc hM
  have hF (x : I) : F x = fun u =>
      ∑ y,if u≠x ∧ target x y then M.weight u y*
        adjacentPositiveWord (fun _=>1) (List.ofFn C) y else 0 := by
    funext u
    unfold F E
    simp only [ite_mul,zero_mul]
  simpa only [adjacentOpenLaterLanding,hF] using h

#print axioms adjacent_open_chord_positive_blocks
end
end JSP960.TrueFourCycle
