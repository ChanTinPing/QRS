module

public import Response.Regular.ShiftProfile
public import Response.Regular.RefinedCost
public import Response.Regular.DiscountedStar
public import Response.Regular.PinCost
public import Response.Regular.CappedCriterion
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {p t z : ℝ}

theorem discounted_refined {d : ℕ} (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (ph : ∀ i : Option C, portMass p i ≤ 2/(Fintype.card C:ℝ))
    (cap : ∀ a b : Labels C, tensor (q p (Fintype.card C)) p a b ≤ 2)
    (hk : 1 ≤ (Fintype.card C:ℝ)) (ht : 0 < t) (lo : 0 ≤ z) (hi : z ≤ 1)
    (T : Labels C → Labels C → ℝ) (nt : ∀ a b, 0 ≤ T a b)
    (test : TestCaps T (tensor (q p (Fintype.card C)) p) (pairPort p)
      (160*softCut (Fintype.card C)/t)) (a : Labels C) :
    let M := slotDiscount (Fintype.card C) d t
    pinCost p d T a z ≤ ∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, refinedCost p d T a z M I J := by
  intro M
  apply refined_cost p T a z (discount_pos hk ht)
  intro I u J v
  have x := pin_activity nt hp hl small lo hi a (base_line_cap hp hl small ph cap a) test u v
  unfold slotDiscount
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (d+1)),
    Nat.cast_nonneg (α:=ℝ) (I.card+J.card)]

def ShiftBounds {C : Type*} [Fintype C] [DecidableEq C] (H : Labels C → Labels C → ℝ)
    (p t : ℝ) : Prop :=
  let k := Fintype.card C
  let J := tensor (C:=C) (q p k) p
  let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
  let V := basicSize (squarePrice p H) (rowError H J)
  let U := 160*softCut k/t
  16 ≤ (k:ℝ) ∧ 0 < p ∧ p ≤ 1/2 ∧ k*p < 1 ∧ 1/2 ≤ q p k ∧ 64/(k:ℝ) ≤ U ∧
  (∀ a b, 0 ≤ T a b) ∧ (∀ a, ∑ b, letterBase p a b*T a b = 1) ∧
  (∀ a, squareProfile (rowShift p T a) (150000*U*(V a)^2) (150000*(V a)^2))

def PreparedTest {C : Type*} [Fintype C] [DecidableEq C] (H : Labels C → Labels C → ℝ)
    (p : ℝ) (d : ℕ) : Prop :=
  let k := Fintype.card C
  let J := tensor (C:=C) (q p k) p
  Balanced k (d+1) p ∧
  (∀ i, ∑ j, out H (i,j) = portMass p i) ∧
  (∀ i, ∑ j, out H (j,i) = portMass p i) ∧
  (∑ a, out H a = 1) ∧
  PortSupport H J (pairPort p) ∧
  (∀ a b, CapReady (H a b) (productTable J (out H) a b)
    (out H a * softCut k) (out H b * softCut k))

def SelectedBounds (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p t : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    let J := tensor (C:=C) (q p (Fintype.card C)) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let M := slotDiscount (Fintype.card C) d t
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
    ShiftBounds H p t ∧ 1 ≤ M ∧ PreparedTest H p d ∧
    ∀ a, 0 < fiber centres ν a →
      F a 0 = 1 ∧ 0 < F a 1 ∧
      ∃ z ∈ Set.Ioo (0:ℝ) 1, log (F a 1) - deriv (F a) 0 ≤
        256*(Fintype.card C:ℝ)^(pairDegree a)*(∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
          refinedCost p d T a z M I J)

theorem selected_bounds {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 16 ≤ (k:ℝ)) (l : 4 ≤ log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hh : p ≤ 1/2) (bl : Balanced k (d+1) p)
    (floor : 1/2 ≤ q p k) (kcap : (q p k/(1-p)^2)^2 ≤ 2) (pc : PortCaps C d p)
    (zm : 1/2 ≤ k*Z p k (d+1)) (dec : (k:ℝ)^2*(1-p)^(d+1) ≤ 2) :
    SelectedBounds C d p t := by
  subst k
  have hl : p < 1 := by linarith
  have caps := joint_caps rfl (by linarith) l hp small hl fp hz bl kcap pc
  intro ν H law pos c sym J T M F
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by linarith
  have valid : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have j := tensor_range (C:=C) hp.le hl hq.le
  have vport := valid_ports fp hz (sub_pos.mpr hl).ne' hq.ne'
  have fl (a b : Labels C) (x : 0 < H a b) : 1/4 ≤ J a b := by
    rcases (j a b).2.2 with z' | g'
    · exact (x.ne' (table_support law vport (paired_positive hp small valid) n
        (by rw [z',zero_mul]))).elim
    · exact le_trans (by nlinarith only [floor]) g'
  have s : PortSupport H J (pairPort p) :=
    ⟨table_pos law n pos,sym,fun a b => (j a b).1,tensor_sym _ _,fl,
      fun a => mul_pos (port_pos hp hl small _) (port_pos hp hl small _)⟩
  have ready := caps ν H law pos c
  have g := capped_budget ht hb sym s.js ready
  have margin := word_margins fp hz law c
  have np := table_unit law n (coupling_sum c valid)
  have pb := port_bounds h bl
  have rows (i) : (∑ j, out H (i,j)) ≤ 2/(Fintype.card C:ℝ) := (margin i).1.trans_le (pb i)
  have cols (i) : (∑ j, out H (j,i)) ≤ 2/(Fintype.card C:ℝ) := (margin i).2.trans_le (pb i)
  have lim : 2/(Fintype.card C:ℝ) ≤ 1/8 := (div_le_iff₀ h).mpr (by linarith)
  have norm (b) : 0 < budgetNorm (cappedTable H J t) H J (pairPort p) (tinyRow H) b := by
    have p' : 0 < (Fintype.card C:ℝ)-1 := by linarith
    exact lt_of_lt_of_le (show 0 < t/16 by positivity)
      (full_normalizer hp.le hl floor ht hb np (fun i => (rows i).trans lim)
        (fun i => (cols i).trans lim) b (fun r => lt_of_lt_of_le
          (by unfold tiny; positivity) (le_of_not_gt (of_decide_eq_false r))) s ready)
  have nt (a b) : 0 ≤ T a b := div_nonneg (budget_nonneg s g _ _) (norm a).le
  have cap (i l) := (j i l).2.1.trans kcap
  have test := test_caps hp.le hl floor ht hb np hk (soft_cut_large (by linarith) l)
    s ready cap rows cols (pc.1 ν H law pos c)
  have hu : 64/(Fintype.card C:ℝ) ≤ 160*softCut (Fintype.card C)/t := by
    rw [le_div_iff₀ ht]
    have b := mul_le_mul_of_nonneg_left hb (show 0 ≤ 64/(Fintype.card C:ℝ) by positivity)
    have e := soft_cut_large (show 2 ≤ (Fintype.card C:ℝ) by linarith) l
    refine b.trans ?_
    rw [show 64/(Fintype.card C:ℝ)*(1/2) = 2*(16/(Fintype.card C:ℝ)) by ring]
    exact mul_le_mul (by norm_num) e (by positivity) (by norm_num)
  refine ⟨⟨hk,hp,hh,small,floor,hu,nt,budget_normalized norm,?_⟩,
    discount_pos (by linarith) ht,
    ⟨bl,fun i => (margin i).1,fun i => (margin i).2,np,s,ready⟩,?_⟩
  · refine shift_profile hp.le hl ht hb H np hk hu floor kcap ?_ ?_ rows cols s ready test
    · intro i
      simp only [pairPort,← Finset.mul_sum,port_unit hq.ne',mul_one]
      exact (margin i).1
    · intro i
      simp only [pairPort,← Finset.sum_mul,port_unit hq.ne',one_mul]
      exact (margin i).2
  intro a ha
  obtain ⟨f,u⟩ := capped_endpoints centres law n pos (paired_positive hp small valid) s g norm ha
  obtain ⟨z,m,e⟩ := pin_cost_bound (sub_pos.mpr hl).ne' hq.ne' T a
    (pin_scale_bound a hl bl h zm dec) f u
  exact ⟨f,u,z,m,e.trans (mul_le_mul_of_nonneg_left (discounted_refined hp hh small pb cap
    (by linarith) ht m.1.le m.2.le T nt test a) (by positivity))⟩

end Response.Regular
