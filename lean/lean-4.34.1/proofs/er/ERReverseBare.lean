module

public import ERReverseReveal
public import ERHistoryTransfer
@[expose] public section

/-! Forgetting one level of every child history gives the stored
outgoing history. Induction therefore reads every level from a
fixed posterior on the compressed alphabet. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

def ShiftClosed {A : Type} [Fintype A] (H : History l) (Γ : Channel A) (v : A → H.J) :=
  ∀ {X Y : Type} (f : H.J → X) (g : H.J → Y),
    (∀ j : Z l, ∀ u w, (∀ a, f (u a) = f (w a)) →
      g (H.build j u) = g (H.build j w)) →
    Reveals Γ (f ∘ v) → Reveals Γ (g ∘ v)

theorem read_tree (P : ER.Law) (D : ℕ) {A : Type} [Fintype A] (Γ : Channel A)
    (v : A → (tree hk hd P l D).J)
    (step : ShiftClosed (tree hk hd P l D) Γ v) : Reveals Γ v := by
  induction D with
  | zero =>
    exact Eventually.of_forall fun _ _ _ _ _ => (@Subsingleton.elim Unit _ _ _)
  | succ D ih =>
    let H := tree hk hd P l D
    let r : (tree hk hd P l (D+1)).J → H.J := trim H.build
    have low : ShiftClosed H Γ (r ∘ v) := by
      intro X Y f g h
      refine step (f ∘ r) (g ∘ r) ?_
      intro j u w he
      exact h j (r ∘ u) (r ∘ w) he
    refine step r id ?_ (ih (r ∘ v) low)
    intro j u w he
    exact congrArg (fun x : Fin j.val → H.J => (⟨j,x⟩ : Layer H.J l)) (funext he)

variable (H : History l)

abbrev reflectTag := Stock.reverse hd (stars hk H.ν H.U H.build) Prod.swap

theorem built_sample (j : Z l) (w : Star l (Tag H.J k) k j)
    (hw : (stars hk H.ν H.U H.build j).w w ≠ 0) (b : Fin (j.val+1)) :
    (w b).tag.1.1 = H.build j (fun a => (w (b.succAbove a)).tag.2.1) := by
  by_contra fail
  have zero (u : Fin (j.val+1) → H.J) (x : Inputs (j.val+1)) :
      (marked hk x u (buildOut (H.build j) u)).w w = 0 := by
    change (∑ z, (conditional hk x).w z *
      (SATGraph.atom (record u (buildOut (H.build j) u) z)).w w) = 0
    apply sum_eq_zero
    intro z _
    have ne : record u (buildOut (H.build j) u) z ≠ w := by
      intro e
      apply fail
      rw [← e]
      rfl
    simp [SATGraph.atom,ne]
  exact hw (by simp only [stars,sample,zero,raw_const])

theorem built_live (j : Z l) (w : Fin (j.val+1) → Letters hd hk H)
    (hw : (tagWord (actual hd hk H) j).w w ≠ 0) (b : Fin (j.val+1)) :
    (w b).val.1.1 = H.build j (fun a => (w (b.succAbove a)).val.2.1) := by
  change (∑ z, (actual hd hk H j).w z *
    (SATGraph.atom (fun a => (z a).tag)).w w) ≠ 0 at hw
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hz,he⟩ := mul_ne_zero_iff.mp hz
  have eq : (fun a => (z a).tag) = w := by
    by_contra ne
    simp [SATGraph.atom,ne] at he
  rw [← eq]
  rw [actual,Stock.point] at hz
  exact built_sample hk H j _ hz b

theorem fixed_shifts (hs : Stationary hk H.ν H.U hd H.build)
    (Γ : Channel (Letters hd hk H)) (fallback : Posterior (Letters hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ) :
    ShiftClosed H Γ (fun a => a.val.1.1) := by
  intro X Y f g step known
  refine reveal_step hd _ _ Γ fallback fix _ _ known ?_
  intro t u v hu hv he
  simp only [Function.comp_apply,built_live hd hk H t.1 u hu,built_live hd hk H t.1 v hv]
  apply step
  intro a
  have := he ⟨t.2.succAbove a, t.2.succAbove_ne a⟩
  simpa only [Function.comp_apply,reflectTag,Stock.reverse_val hd _
    Prod.swap (symmetric hk H.ν H.U hd H.build hs),Prod.swap] using this

theorem fixed_reveals {P : ER.Law} (fixed : Fixed hk hd P l) (D : ℕ)
    (Γ : Channel (Letters hd hk (tree hk hd P l D)))
    (fallback : Posterior (Letters hd hk (tree hk hd P l D)))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk (tree hk hd P l D))
      (reflectTag hd hk (tree hk hd P l D)) fallback Γ) :
    Reveals Γ (fun a => a.val.1.1) :=
  read_tree hd hk P D Γ _ (fixed_shifts hd hk _ (tree_exact hk hd fixed D).2 Γ fallback fix)

#print axioms fixed_reveals
end Response.ERLower.WordKernel
