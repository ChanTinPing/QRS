module

public import Response.Regular.SelectedBounds
public import Response.Regular.DiffuseActual
public import Response.Regular.ScarceBound
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p η t : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

/-- All hard source labels. Large-error rows need only the second conclusion
for the separate exceptional-row calculation. -/
theorem hard_input_rows (hk : 10^15 ≤ (Fintype.card C:ℝ))
    (ht : 0 < t) (hb : t ≤ 1/2) (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (threshold : η ≤ 1/10^13)
    (cut : ∀ i j, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1))
    (shift : ShiftBounds H p t) (data : PreparedTest H p d)
    (a : Labels C) (hard : hardPair a = true) :
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let e := rowError H J a
    let g := fun x => letterBase p a x*T a x
    (e ≤ (1/10^20)/(k:ℝ) → ∀ z ∈ Set.Icc (0:ℝ) 1,
      RegularInput a (bareInput p T a z) ((1-1/1000000)/(k:ℝ)) ((1/10^9)/(k:ℝ))) ∧
    (scarce a g k:ℝ) ≤ 128000*k*e := by
  intro k J T e g
  obtain ⟨_,hp,hh,small,hq,_,nt,norm,_⟩ := shift
  obtain ⟨bl,er,ec,unit,s,ready⟩ := data
  have h : 0 < (k:ℝ) := by unfold k; linarith
  have hl : p < 1 := by linarith
  have qp : 0 < q p k := by unfold k; linarith
  obtain ⟨floor,cap,d,ref⟩ := diffuse_actual hk hp small bl law pos threshold cut er ec
  have n : ∑ x, letterBase p a x = 1 := tensor_unit (sub_pos.mpr hl).ne' qp.ne' _
  have P : RegularInput a (letterBase p a) ((1-1/10000000)/(k:ℝ)) ((1/10^10)/(k:ℝ)) := by
    have r := diffuse_input h hp.le hl qp.le floor cap a hard (pairPort p)
      (fun i => (s.mp i).le) (pair_unit qp.ne') ref (show 1/16 ≤ ∑ x, letterBase p a x by
        rw [n]; norm_num)
    have eq : normalized (letterBase p a) = letterBase p a := by
      funext i
      rw [normalized,n,div_one]
    rw [← eq]; exact r
  have pb (i : Option C) : portMass p i ≤ 1/8 := by
    refine (port_bounds h bl i).trans ((div_le_iff₀ h).mpr ?_)
    unfold k; linarith
  have rows (i) := (er i).trans_le (pb i)
  have cols (i) := (ec i).trans_le (pb i)
  let y := fun x => J a x*out H x
  have ny (x) : 0 ≤ y x := mul_nonneg (s.jp a x) (out_nn s.hx x)
  have py := hard_normalizer a hp.le hl hq (out_nn s.hx) unit rows cols ny
    (fun x _ => half_le_self (ny x))
  have rw' := diffuse_input h hp.le hl qp.le floor cap a hard (out H) (out_nn s.hx) unit d py
  have ok (u : tinyRow H a = false) : 0 < out H a := by
    have a' : 0 < (Fintype.card C:ℝ)-1 := by linarith
    exact lt_of_lt_of_le (by unfold tiny; positivity) (le_of_not_gt (of_decide_eq_false u))
  have m := full_normalizer hp.le hl hq ht hb unit rows cols a ok s ready
  have pg (x) : 0 ≤ g x := mul_nonneg (mul_nonneg (s.jp a x) (s.mp x).le) (nt a x)
  have dist : distSq g (normalized y) ≤ 64*e := by
    have eq : g = normalized (rawRow (cappedTable H J t) H J (pairPort p) (tinyRow H) a) := by
      funext i
      unfold g T normalized budgetFactor
      rw [← mul_div_assoc]; rfl
    rw [eq]
    exact normalized_hellinger s ht hb ready a ok (lt_of_lt_of_le (by positivity) m) py
  exact ⟨fun low _ hz => regular_segment a T (regular_weaken a _ h P)
    (regular_transfer h pg (norm a) rw' low dist) hz,scarce_bound h pg rw' dist⟩

end Response.Regular
