module

public import Response.Regular.RawHellinger
public import Response.Regular.ScaleProfile
public import Response.Regular.WordCosts
public import Response.Regular.TransferDeriv
public import Response.Regular.BudgetCancel
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p t U : ℝ}

theorem shift_profile (hp : 0 ≤ p) (hl : p < 1) (ht : 0 < t) (hb : t ≤ 1/2)
    (H : Labels C → Labels C → ℝ) (unit : ∑ a, out H a = 1) :
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let μ := pairPort (C:=C) p
    let M := cappedTable H J t
    let T := budgetFactor M H J μ (tinyRow H)
    let V := basicSize (squarePrice p H) (rowError H J)
    16 ≤ (k:ℝ) → 64/(k:ℝ) ≤ U → 1/2 ≤ q p k → (q p k/(1-p)^2)^2 ≤ 2 →
    (∀ i, ∑ j, out H (i,j) = ∑ j, μ (i,j)) →
    (∀ i, ∑ j, out H (j,i) = ∑ j, μ (j,i)) →
    (∀ i, (∑ j, out H (i,j)) ≤ 2/(k:ℝ)) →
    (∀ i, (∑ j, out H (j,i)) ≤ 2/(k:ℝ)) →
    PortSupport H J μ →
    (∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut k) (out H b*softCut k)) →
    TestCaps T J μ U →
    ∀ a, squareProfile (rowShift p T a) (150000*U*(V a)^2) (150000*(V a)^2) := by
  intro k J μ M T V hk hu hq cap er ec rows cols s c test a
  have pos : 0 < (k:ℝ) := by linarith
  have qp : 0 < q p k := by linarith
  have lim : 2/(k:ℝ) ≤ 1/8 := (div_le_iff₀ pos).mpr (by linarith)
  have ok (i) (e : tinyRow H i = false) : 0 < out H i := by
    have w : 0 < (Fintype.card C:ℝ)-1 := by change 0 < (k:ℝ)-1; linarith
    exact lt_of_lt_of_le (by unfold tiny; positivity) (le_of_not_gt (of_decide_eq_false e))
  have norm (i) : 0 < budgetNorm M H J μ (tinyRow H) i := by
    exact lt_of_lt_of_le (show 0 < t/16 by positivity)
      (full_normalizer hp hl hq ht hb unit (fun j => (rows j).trans lim)
        (fun j => (cols j).trans lim) i (ok i) s c)
  let y := fun b => J a b*out H b
  let P := fun b => J a b*μ b
  let g := fun b => P b*T a b
  let w := normalized y
  have gu : ∑ b, g b = 1 := budget_normalized norm a
  have gc : hardLines g U := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact test.2 a j
  have n : ∑ b, P b = 1 := tensor_unit (sub_pos.mpr hl).ne' qp.ne' _
  obtain ⟨floor,nw,wu,wc,l,r,b⟩ := reference_profile a hk rfl (out_nn s.hx)
    (fun i => (s.mp i).le) unit er ec rows cols hp hl hq cap n
  have dist : distSq g w ≤ 64*rowError H J a := by
    have e : g = normalized (rawRow M H J μ (tinyRow H) a) := by
      funext b
      unfold g P T normalized budgetFactor
      rw [← mul_div_assoc]; rfl
    rw [e]
    exact normalized_hellinger s ht hb c a (ok a) (norm a) floor
  have wcu : hardLines w U := fun i h =>
    ⟨((wc i h).1.trans hu),((wc i h).2.trans hu)⟩
  have z : rowShift p T a = g-P := by
    funext i
    simp only [rowShift,g,P,Pi.sub_apply,mul_sub,mul_one,J,μ,k]
  rw [z]
  have j := hard_profile (P := P) (test.1 a) nw gu wu
    (le_trans (by positivity) hu) gc wcu dist l r b
  exact scale_profile j (by linarith : (1:ℝ) ≤ k) hu
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Response.Regular
