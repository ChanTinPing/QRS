module

public import ERReverseOsc
@[expose] public section

/-! A changed input reaches exactly one child of the new bare label.
Forgetting the last generation can only reduce the range of changes. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Probe Macro
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (P : ER.Law)

theorem extend_update {J : Type} (B : Builder J l) (j : Z l)
    (u : Fin j.val → Layer J l) (a : Fin j.val) (v : Layer J l) :
    extend B j (Function.update u a v) =
      Gauge.changeAt (extend B j u) a (trim B v) := by
  apply congrArg (fun w : Fin j.val → J => (⟨j,w⟩ : Layer J l))
  change trim B ∘ Function.update u a v = Function.update (trim B ∘ u) a (trim B v)
  funext b
  by_cases e : b = a
  · subst b
    simp
  simp [Function.update_of_ne e]

theorem osc_trim (D r : ℕ) (hr : r ≤ D) (y : Layer (tree hk hd P l D).J l)
    (f : (tree hk hd P l D).J → ℝ) :
    (osc hd hk P l (D+1) r).read y (f ∘ trim (tree hk hd P l D).build) ≤
      (osc hd hk P l D r).read (trim (tree hk hd P l D).build y) f := by
  induction D generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst r
    rw [osc,osc]
    exact sup'_le ⟨y,mem_univ _⟩ _ fun z _ => Gauge.le_root (trim (tree hk hd P l 0).build z) _ f
  | succ D ih =>
    cases r with
    | zero =>
      rw [osc,osc]
      exact sup'_le ⟨y,mem_univ _⟩ _ fun z _ => Gauge.le_root (trim (tree hk hd P l (D+1)).build z) _ f
    | succ r =>
      let B := (tree hk hd P l D).build
      obtain ⟨j,u⟩ := y
      rw [osc,osc.eq_3]
      change (∑ a, (osc hd hk P l (D+1) r).read (u a)
        (fun z => f (extend B j (Function.update u a z)))) ≤
        ∑ a : Fin j.val, (osc hd hk P l D r).read (trim B (u a))
          (f ∘ Gauge.changeAt (extend B j u) a)
      refine sum_le_sum fun a _ => ?_
      refine le_trans ?_ (ih r (by omega) (u a) (f ∘ Gauge.changeAt (extend B j u) a))
      exact Gauge.mono _ _ fun z => (congrArg f (extend_update B j u a z)).le

theorem osc_next (D r : ℕ) (hr : r < D) (j : Z l)
    (u : Fin j.val → (tree hk hd P l D).J) (f : (tree hk hd P l D).J → ℝ) :
    (∑ a, (osc hd hk P l D r).read (u a) (fun z =>
      f ((tree hk hd P l D).build j (Function.update u a z)))) ≤
      (osc hd hk P l D (r+1)).read ((tree hk hd P l D).build j u) f := by
  cases D with
  | zero => omega
  | succ D =>
    let B := (tree hk hd P l D).build
    rw [osc.eq_3]
    change (∑ a, (osc hd hk P l (D+1) r).read (u a)
      (fun z => f (extend B j (Function.update u a z)))) ≤
      ∑ a : Fin j.val, (osc hd hk P l D r).read (trim B (u a))
        (f ∘ Gauge.changeAt (extend B j u) a)
    refine sum_le_sum fun a _ => ?_
    refine le_trans ?_ (osc_trim hd hk P D r (by omega) (u a) (f ∘ Gauge.changeAt (extend B j u) a))
    exact Gauge.mono _ _ fun z => (congrArg f (extend_update B j u a z)).le

#print axioms osc_next
end Response.ERLower.WordKernel
