module

public import RemovalTerminalLawEarlyTrackingMartingale
@[expose] public section

/-! Deterministic phase comparison for the accepted-index tracking argument. -/
namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

/-- Accepted-index comparison with a summable local drift error. The same
    uniform bound applies before a data-dependent stopping index, by
    taking `n` to be any index at which all earlier recurrences hold. -/
theorem tracking_discrete_gronwall (a D : ℕ → ℝ) (B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (ha : ∀ i < n, 0 ≤ a i) (hD : ∀ i ≤ n, D i ≤ B + ∑ j ∈ Finset.range i, a j * D j) :
    D n ≤ B * Real.exp (∑ j ∈ Finset.range n, a j) := by
  let G (i : ℕ) := B + ∑ j ∈ Finset.range i, a j * D j
  have hmono (i : ℕ) (hi : i ≤ n) :
      G i ≤ B * Real.exp (∑ j ∈ Finset.range i, a j) := by
    induction i with
    | zero => simp [G]
    | succ i ih =>
      have hic : i ≤ n := (Nat.le_succ i).trans hi
      have hai : 0 ≤ a i := ha i hi
      have hone : 0 ≤ 1 + a i := by linarith
      have hd : D i ≤ G i := hD i hic
      have hstep : G (i+1) = G i + a i * D i := by
        simp only [G, Finset.sum_range_succ]
        ring
      rw [hstep, Finset.sum_range_succ, Real.exp_add]
      calc
        _ ≤ (1+a i)*G i := by nlinarith [mul_le_mul_of_nonneg_left hd hai]
        _ ≤ (1+a i) * (B*Real.exp (∑ j ∈ Finset.range i, a j)) :=
          mul_le_mul_of_nonneg_left (ih hic) hone
        _ ≤ Real.exp (a i) * (B*Real.exp (∑ j ∈ Finset.range i, a j)) :=
          mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (a i))
            (mul_nonneg hB (Real.exp_nonneg _))
        _ = _ := by ring
  exact (hD n le_rfl).trans (hmono n le_rfl)

/-- Explicit factor for accepted-index drift errors with denominator
    equal to the remaining edge count. The per-step logarithmic factor
    upper bounds the harmonic sum by the ratio of initial and final edge
    counts, avoiding an extra polynomial cost in the total number of
    accepted steps. -/
theorem tracking_reciprocal_edge_sum (m₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀ - 3*(n : ℝ)) :
    (∑ i ∈ Finset.range n, 3 / (m₀ - 3*(i : ℝ))) ≤
      Real.log m₀ - Real.log (m₀ - 3*(n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < m₀ - 3*(n : ℝ) := by push_cast at hm; linarith
    have hm' : 0 < m₀ - 3*((n : ℝ)+1) := by simpa using hm
    let m := m₀-3*(n:ℝ)
    have hnext : m₀ - 3*((n : ℝ)+1) = m-3 := by dsimp [m]; ring
    have hlast : 3 / m ≤ Real.log m - Real.log (m-3) := by
      have hratio : 0 < m/(m-3) := div_pos hpos (hnext ▸ hm')
      have H := Real.one_sub_inv_le_log_of_pos hratio
      rw [Real.log_div hpos.ne' (hnext ▸ hm').ne', inv_div] at H
      rw [show 1 - (m-3)/m = 3/m by rw [sub_div, div_self (show m ≠ 0 from hpos.ne'), sub_sub_cancel]] at H
      exact H
    rw [Finset.sum_range_succ, Nat.cast_succ, hnext]
    linarith [ih hpos]


/-- Transfer the exact finite discrepancy budgets to the mean-field
    accepted-step drift. Here m is the actual remaining edge count,
    y the proposed common codegree center, r the number of protected
    edges, A the allowed triangle count and J the rooted loss numerator.
    This is a deliberately robust bound, not optimal self-correction. -/
theorem tracking_meanField_drift_error
    (m y r Δ C A J : ℝ)
    (hm : 0 < m) (hy : 0 < y) (hym : y ≤ m)
    (hr : 0 ≤ r) (hrm : r ≤ m/24)
    (hΔ : 0 ≤ Δ) (hΔy : Δ ≤ y/4)
    (hC : |C-y| ≤ Δ)
    (hAlo : m*(y-Δ)-3*r*(y+Δ) ≤ 3*A) (hAhi : 3*A ≤ m*(y+Δ))
    (hJlo : (C-r)*(2*(y-Δ-r)-1) ≤ J) (hJhi : J ≤ 2*C*(y+Δ)) :
    |J/A - (6*y/m-9*y/m^2)| ≤ (50*Δ + 150*(r+1))/m := by
  have hCy := abs_le.mp hC
  have hC0 : 0 ≤ C := by linarith [hCy.1]
  have hCu : C ≤ 3*y/2 := by linarith [hCy.2]
  have hAy : m*y/2 ≤ 3*A := by
    have h1 := mul_le_mul_of_nonneg_left hΔy hm.le
    have h2 := mul_le_mul_of_nonneg_left (show y+Δ ≤ 5*y/4 by linarith) hr
    have h3 := mul_le_mul_of_nonneg_right hrm hy.le
    nlinarith [h1,h2,h3]
  have hA : 0 < A := by
    have hp := mul_pos hm hy
    linarith
  have hAv : |3*A-m*y| ≤ m*Δ + 4*r*y := by
    have hh := mul_le_mul_of_nonneg_left (show y+Δ ≤ 5*y/4 by linarith) hr
    have hr0 := mul_nonneg hr hy.le
    apply abs_le.mpr
    constructor <;> nlinarith [hAlo,hAhi,hh,hr0]
  have hJv : |J-2*C*y| ≤ 3*y*Δ + (6*r+2)*y := by
    have h1 := mul_le_mul_of_nonneg_right hCu hΔ
    have h2 := mul_le_mul_of_nonneg_right hCu (show 0 ≤ 2*r+1 by linarith)
    have h3 := mul_nonneg hr hΔ
    have h4 := sq_nonneg r
    have h5 := mul_nonneg hr hy.le
    apply abs_le.mpr
    constructor <;> nlinarith [hJlo,hJhi,h1,h2,h3,h4,h5]
  have hMemb : m*y ≤ 6*A := by linarith
  have hbound1 : |(J-2*C*y)/A| ≤ (18*Δ+(36*r+12))/m := by
    rw [abs_div, abs_of_pos hA]
    apply (div_le_iff₀ hA).mpr
    have h1 := mul_le_mul_of_nonneg_left hMemb
      (show 0 ≤ (3*Δ+6*r+2)/m by positivity)
    have hZ : (3*Δ+6*r+2)/m*(m*y) = 3*y*Δ+(6*r+2)*y := by
      field_simp [hm.ne']; ring
    rw [hZ] at h1
    have hscale : (18*Δ+(36*r+12))/m*A = (3*Δ+6*r+2)/m*(6*A) := by ring
    rw [hscale]
    exact hJv.trans h1
  have hbound2 : |2*C*y/A-6*C/m| ≤ (18*Δ+72*r)/m := by
    have hEq : 2*C*y/A-6*C/m = (6*C/m)*((m*y-3*A)/(3*A)) := by
      field_simp [hm.ne',hA.ne']; ring
    rw [hEq,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hC0) hm.le),
      abs_div, abs_of_pos (by positivity : 0 < 3*A)]
    have hsmall : |m*y-3*A|/(3*A) ≤ (2*Δ+8*r)/y := by
      apply (div_le_iff₀ (by positivity : 0 < 3*A)).mpr
      have hh := mul_le_mul_of_nonneg_left hAy
        (show 0 ≤ (2*Δ+8*r)/y by positivity)
      have hEq2 : (2*Δ+8*r)/y*(m*y/2) = m*Δ+4*r*m := by field_simp [hy.ne']; ring
      rw [hEq2] at hh
      have hbase : |m*y-3*A| ≤ m*Δ+4*r*m := by
        rw [abs_sub_comm]
        exact hAv.trans (by nlinarith [mul_le_mul_of_nonneg_left hym hr])
      exact hbase.trans hh
    calc
      _ ≤ (6*C/m)*((2*Δ+8*r)/y) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ (9*y/m)*((2*Δ+8*r)/y) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hm.le) (by positivity)
      _ = _ := by field_simp [hm.ne',hy.ne']; ring
  have hbound3 : |6*C/m-(6*y/m-9*y/m^2)| ≤ (6*Δ+9)/m := by
    have hEq : 6*C/m-(6*y/m-9*y/m^2) = (6*(C-y))/m + 9*y/m^2 := by ring
    rw [hEq]
    have h1 : |(6*(C-y))/m| ≤ (6*Δ)/m := by
      rw [abs_div,abs_mul,abs_of_nonneg hm.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hm.le
    have h2 : |9*y/m^2| ≤ 9/m := by
      rw [abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
      have h' : 9/m*m^2 = 9*m := by field_simp [hm.ne']
      rw [h']
      linarith
    calc
      _ ≤ |(6*(C-y))/m| + |9*y/m^2| := abs_add_le _ _
      _ ≤ (6*Δ)/m+9/m := add_le_add h1 h2
      _ = _ := (add_div _ _ _).symm
  have hEq : J/A - (6*y/m-9*y/m^2) =
      (J-2*C*y)/A + (2*C*y/A-6*C/m) + (6*C/m-(6*y/m-9*y/m^2)) := by ring
  rw [hEq]
  calc
    _ ≤ (|(J-2*C*y)/A| + |2*C*y/A-6*C/m|) + |6*C/m-(6*y/m-9*y/m^2)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ((18*Δ+(36*r+12))/m + (18*Δ+72*r)/m) + (6*Δ+9)/m :=
      add_le_add (add_le_add hbound1 hbound2) hbound3
    _ ≤ _ := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hm.le


open TerminalInvariants RemovalProcess

/-- The accepted-step mean-field discrepancy for the actual ordinary kernel
    in a graph already inside its codegree tracking window. -/
theorem actual_tracking_meanField_error (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) (y Δ : ℝ) (L U : ℕ)
    (hseed : ∀ f ∈ F, f ∈ g)
    (htrack : ∀ f ∈ g, L ≤ (allPairWedges T g f).card ∧ (allPairWedges T g f).card ≤ U)
    (hCt : L ≤ (allPairWedges T g e).card)
    (hwin : |((allPairWedges T g e).card : ℝ)-y| ≤ Δ)
    (hL : y-Δ ≤ (L : ℝ)) (hU : (U : ℝ) ≤ y+Δ)
    (hLr : F.card+1 ≤ L)
    (hy : 0 < y) (hym : y ≤ (g.toFinset.card : ℝ))
    (hrm : (F.card : ℝ) ≤ (g.toFinset.card : ℝ)/24)
    (hΔ : 0 ≤ Δ) (hΔy : Δ ≤ y/4) :
    let m := (g.toFinset.card : ℝ);
    |trackedDrift T g F e - (6*y/m-9*y/m^2)| ≤ (50*Δ+150*((F.card : ℝ)+1))/m := by
  dsimp only
  let m := (g.toFinset.card : ℝ)
  let r := (F.card : ℝ)
  let A := ((ordinaryChoices T g F).card : ℝ)
  let C := ((allPairWedges T g e).card : ℝ)
  let J := ∑ u ∈ ordinaryChoices T g F, trackedLoss T g e u
  have hm : 0 < m := hy.trans_le hym
  have hmed (f : Edge) (hf : f ∈ g) :
      y-Δ ≤ ((trackingWedges T g f).card : ℝ) ∧
      ((trackingWedges T g f).card : ℝ) ≤ y+Δ := by
    have hh := htrack f hf
    rw [allPairWedges_eq_live T g f hf] at hh
    exact ⟨hL.trans (by exact_mod_cast hh.1), (by exact_mod_cast hh.2 : _ ≤ (U : ℝ)).trans hU⟩
  have hAv : 3 * ((liveProposals T g).card : ℝ) ≤ m*(y+Δ) := by
    rw [← liveProposals_card_via_codegrees]
    calc
      _ ≤ ∑ _ ∈ g.toFinset, (y+Δ) :=
        Finset.sum_le_sum fun f hf => (hmed f (List.mem_toFinset.mp hf)).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hAL : m*(y-Δ) ≤ 3 * ((liveProposals T g).card : ℝ) := by
    rw [← liveProposals_card_via_codegrees]
    calc
      _ = ∑ _ ∈ g.toFinset, (y-Δ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun f hf => (hmed f (List.mem_toFinset.mp hf)).1
  have hfr : (∑ f ∈ F, ((trackingWedges T g f).card : ℝ)) ≤ r*(y+Δ) := by
    calc
      _ ≤ ∑ _ ∈ F, (y+Δ) := Finset.sum_le_sum fun f hf => (hmed f (hseed f hf)).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  obtain ⟨hA1,hA2⟩ := ordinary_totalChoices_deficit T g F
  have hA1r : A ≤ ((liveProposals T g).card : ℝ) := by
    dsimp [A]
    exact_mod_cast hA1
  have hA2r : ((liveProposals T g).card : ℝ) ≤
      A + ∑ f ∈ F, ((trackingWedges T g f).card : ℝ) := by
    dsimp only [A]
    exact_mod_cast hA2
  have hAhi : 3*A ≤ m*(y+Δ) := by linarith
  have hAlo : m*(y-Δ)-3*r*(y+Δ) ≤ 3*A := by linarith
  obtain ⟨hJ1,hJ2⟩ := allPair_loss_robust_tracking T g F e L U htrack
  have hJhi : J ≤ 2*C*(y+Δ) := by
    have hh : J ≤ C*(2*(U:ℝ)) := by
      dsimp [J,C,trackedLoss]
      exact_mod_cast hJ2
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ C by positivity)])
  have hrL : F.card ≤ L := by omega
  have hrC : F.card ≤ (allPairWedges T g e).card := hrL.trans hCt
  have h1 : 1 ≤ 2*(L-F.card) := by omega
  have hJ1r : (C-r)*(2*((L:ℝ)-r)-1) ≤ J := by
    have hJ1' := (Nat.cast_le (α := ℝ)).mpr hJ1
    rw [Nat.cast_mul, Nat.cast_sub hrC, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hrL] at hJ1'
    simpa [C,r,J,trackedLoss] using hJ1'
  have hJlo : (C-r)*(2*(y-Δ-r)-1) ≤ J := by
    have hh : 0 ≤ C-r := by
      have hh' : (F.card : ℝ) ≤ ((allPairWedges T g e).card : ℝ) := by exact_mod_cast hrC
      linarith
    exact (mul_le_mul_of_nonneg_left (by linarith) hh).trans hJ1r
  exact tracking_meanField_drift_error m y r Δ C A J hm hy hym (Nat.cast_nonneg _) hrm
    hΔ hΔy hwin hAlo hAhi hJlo hJhi


/-- Integrated error inflation using the real accepted-step denominator
    m₀−3i. For a remaining edge fraction p, the robust absolute
    envelope incurs p^(-50/3), not any factor exponential in n². -/
theorem tracking_countdown_gronwall (m₀ : ℝ) (D : ℕ → ℝ) (B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hm : 0 < m₀ - 3*(n : ℝ))
    (hD : ∀ i ≤ n, D i ≤ B + ∑ j ∈ Finset.range i,
      (50/(m₀ - 3*(j : ℝ))) * D j) :
    D n ≤ B * Real.exp ((50/3) * (Real.log m₀ - Real.log (m₀-3*(n : ℝ)))) := by
  have ha (i : ℕ) (hi : i < n) : 0 ≤ 50 / (m₀ - 3*(i : ℝ)) := by
    have hh : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi.le
    exact div_nonneg (by norm_num) (by linarith)
  have h := tracking_discrete_gronwall (fun i => 50/(m₀ - 3*(i : ℝ))) D B n hB ha hD
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have hsum : (∑ i ∈ Finset.range n, 50/(m₀-3*(i : ℝ))) =
      (50/3) * ∑ i ∈ Finset.range n, 3/(m₀-3*(i : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (tracking_reciprocal_edge_sum m₀ n hm) (by norm_num)


theorem trackingCompensator_telescope (T : Finset Offer) (F : Finset Edge)
    (S : ℕ → TrackingState) (U : ℕ → Offer) (e : Edge) (n : ℕ)
    (hS : ∀ i < n, S (i+1) = trackingNext T F (S i) (U i)) :
    (S n).compensator e = (S 0).compensator e +
      ∑ i ∈ Finset.range n, trackedDrift T (S i).graph F e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hS n (Nat.lt_succ_self n)]
    simp only [trackingNext]
    rw [ih (fun i hi => hS i (hi.trans (Nat.lt_succ_self n))), Finset.sum_range_succ]
    ring

theorem tracking_reference_telescope (y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (y i-y (i+1))) = y 0-y n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Bootstrap on an actual accepted history before its first departure
    from a tracking window. D is the maximum codegree deviation, which
    can be specified by an attaining pair in the finite pair roster. -/
theorem actual_tracking_history_bootstrap (T : Finset Offer) (F : Finset Edge)
    (S : ℕ → TrackingState) (U : ℕ → Offer) (E : Finset Edge)
    (C : Edge → ℝ) (y D : ℕ → ℝ) (m₀ x x₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀)
    (hS : ∀ i < n, S (i+1) = trackingNext T F (S i) (U i))
    (hInv : trackingInvariant T C (S 0))
    (hinit : ∀ e ∈ E, |C e-y 0| ≤ x₀ ∧ (S 0).compensator e = 0)
    (hnoise : ∀ i ≤ n, ∀ e ∈ E, |(S i).centered e| ≤ x)
    (hD : ∀ i ≤ n, ∃ e ∈ E, D i = |((allPairWedges T (S i).graph e).card : ℝ)-y i|)
    (hlocal : ∀ j < n, ∀ e ∈ E,
      |trackedDrift T (S j).graph F e - (y j-y (j+1))| ≤
        (50*D j+150*((F.card:ℝ)+1))/(m₀-3*(j:ℝ))) :
    D n ≤ (x₀+x+50*((F.card:ℝ)+1)*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))) *
      Real.exp ((50/3)*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))) := by
  let b := Real.log m₀-Real.log (m₀-3*(n:ℝ))
  have hb : 0 ≤ b := by
    have hmn : m₀-3*(n:ℝ) ≤ m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact sub_nonneg.mpr (Real.log_le_log hm hmn)
  let B := x₀+x+50*((F.card:ℝ)+1)*b
  change D n ≤ B*Real.exp ((50/3)*b)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply tracking_countdown_gronwall m₀ D B n hB hm
  intro i hi
  obtain ⟨e,he,hEi⟩ := hD i hi
  have hInv' (j : ℕ) (hj : j ≤ n) : trackingInvariant T C (S j) := by
    induction j with
    | zero => exact hInv
    | succ j hj' =>
      rw [hS j hj]
      exact trackingInvariant_next T F C _ _ (hj' ((Nat.le_succ j).trans hj))
  have hcomp := trackingCompensator_telescope T F S U e i (fun j hj => hS j (hj.trans_le hi))
  have hcenter := (hInv' i hi).2 e
  have heq : ((allPairWedges T (S i).graph e).card : ℝ)-y i =
      ((C e-y 0)-(S i).centered e) -
        ∑ j ∈ Finset.range i, (trackedDrift T (S j).graph F e - (y j-y (j+1))) := by
    rw [Finset.sum_sub_distrib, tracking_reference_telescope]
    linarith [(hinit e he).2]
  rw [hEi,heq]
  have htriangle (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  calc
    _ ≤ (|C e-y 0|+|(S i).centered e|) +
          ∑ j ∈ Finset.range i, |trackedDrift T (S j).graph F e-(y j-y (j+1))| :=
        (htriangle _ _).trans
          (add_le_add (htriangle _ _) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (x₀+x) + ∑ j ∈ Finset.range i,
        (50*D j+150*((F.card:ℝ)+1))/(m₀-3*(j:ℝ)) :=
      add_le_add (add_le_add (hinit e he).1 (hnoise i hi e he))
        (Finset.sum_le_sum fun j hj => hlocal j ((Finset.mem_range.mp hj).trans_le hi) e he)
    _ = x₀+x + (∑ j ∈ Finset.range i, 50/(m₀-3*(j:ℝ))*D j) +
        50*((F.card:ℝ)+1)*(∑ j ∈ Finset.range i, 3/(m₀-3*(j:ℝ))) := by
      have hs : (∑ j ∈ Finset.range i, (50*D j+150*((F.card:ℝ)+1))/(m₀-3*(j:ℝ))) =
          (∑ j ∈ Finset.range i, 50/(m₀-3*(j:ℝ))*D j) +
          50*((F.card:ℝ)+1)*(∑ j ∈ Finset.range i, 3/(m₀-3*(j:ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hs]
      ring
    _ ≤ _ := by
      have hij : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      have hm_i : 0 < m₀-3*(i:ℝ) := by linarith
      have hb_i : Real.log m₀-Real.log (m₀-3*(i:ℝ)) ≤ b := by
        dsimp [b]
        have hh := Real.log_le_log hm (show m₀-3*(n:ℝ) ≤ m₀-3*(i:ℝ) by linarith)
        linarith
      have hh := (tracking_reciprocal_edge_sum m₀ i hm_i).trans hb_i
      have hc := mul_le_mul_of_nonneg_left hh (show 0 ≤ 50*((F.card:ℝ)+1) by positivity)
      dsimp [B]
      linarith


theorem accepted_reference_step (m₀ N : ℝ) (i : ℕ) (hm₀ : m₀ ≠ 0)
    (hm : m₀-3*(i:ℝ) ≠ 0) :
    let m := m₀-3*(i:ℝ);
    let y := N*(m/m₀)^2;
    y - N*((m₀-3*((i+1:ℕ):ℝ))/m₀)^2 = 6*y/m-9*y/m^2 := by
  dsimp only
  push_cast
  field_simp [hm₀,hm]
  ring

/-- Exclude the very first exit from the codegree tracking window.
    The drift formula is needed only before exit, while the innovation
    bound includes the state at exit. The right-hand bound is explicit
    at every accepted index. -/
theorem actual_tracking_history_close (T : Finset Offer) (F : Finset Edge)
    (S : ℕ → TrackingState) (U : ℕ → Offer) (E : Finset Edge)
    (C : Edge → ℝ) (y D : ℕ → ℝ) (m₀ x x₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀)
    (hS : ∀ i < n, S (i+1) = trackingNext T F (S i) (U i))
    (hInv : trackingInvariant T C (S 0))
    (hinit : ∀ e ∈ E, |C e-y 0| ≤ x₀ ∧ (S 0).compensator e = 0)
    (hnoise : ∀ i ≤ n, ∀ e ∈ E, |(S i).centered e| ≤ x)
    (hD : ∀ i ≤ n, ∃ e ∈ E, D i = |((allPairWedges T (S i).graph e).card : ℝ)-y i|)
    (hlocal : ∀ j < n, D j ≤ y j/4 → ∀ e ∈ E,
      |trackedDrift T (S j).graph F e - (y j-y (j+1))| ≤
        (50*D j+150*((F.card:ℝ)+1))/(m₀-3*(j:ℝ)))
    (hroom : ∀ i ≤ n,
      (x₀+x+50*((F.card:ℝ)+1)*(Real.log m₀-Real.log (m₀-3*(i:ℝ)))) *
        Real.exp ((50/3)*(Real.log m₀-Real.log (m₀-3*(i:ℝ)))) ≤ y i/4) :
    ∀ i ≤ n, D i ≤ y i/4 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hpos : 0 < m₀-3*(i:ℝ) := by
      have hc : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      linarith
    exact (actual_tracking_history_bootstrap T F S U E C y D m₀ x x₀ i hpos hx hx₀
      (fun j hj => hS j (hj.trans_le hi)) hInv hinit
      (fun j hj => hnoise j (hj.trans hi))
      (fun j hj => hD j (hj.trans hi))
      (fun j hj => hlocal j (hj.trans_le hi) (ih j hj (hj.le.trans hi)))).trans (hroom i hi)


noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Signed local correction after subtracting the global mean allowed
    incidence from each genuine arm. -/
noncomputable def signedArmCorrection (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) : ℝ :=
  let A := ordinaryChoices T g F
  let c := 3*(A.card : ℝ)/(g.toFinset.card : ℝ)
  ∑ t ∈ allPairWedges T g e,
    (((ordinaryIncidence A (wedgeArm₁ e t) : ℝ)-c) +
      ((ordinaryIncidence A (wedgeArm₂ e t) : ℝ)-c) -
      if t ∈ A then (1:ℝ) else 0)

/-- The centering in the signed drift is the exact arithmetic mean of
    allowed incidences over the current graph's existing edges. -/
theorem ordinaryIncidence_sum_eq (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    (∑ e ∈ g.toFinset, (ordinaryIncidence (ordinaryChoices T g F) e : ℝ)) =
      3* ((ordinaryChoices T g F).card : ℝ) := by
  classical
  let A := ordinaryChoices T g F
  have hh (e : Edge) : (ordinaryIncidence A e : ℝ) =
      ∑ t ∈ A.filter (fun t => e ∈ offerEdges t), (1:ℝ) := by
    simp [ordinaryIncidence,mem_offerEdges]
  change (∑ e ∈ g.toFinset, (ordinaryIncidence A e : ℝ)) = 3*(A.card:ℝ)
  simp only [hh]
  rw [seed_weighted_wedge_sum]
  have h3 (t : Offer) (ht : t ∈ A) : targetMultiplicity g.toFinset t = 3 := by
    have he := eligible_iff_edges.mp ((Finset.mem_filter.mp ht).2.1)
    unfold targetMultiplicity
    rw [Finset.inter_eq_left.mpr (fun e h => List.mem_toFinset.mpr (he _ ((mem_offerEdges _ _).mp h))),
      card_offerEdges]
  calc
    _ = ∑ _ ∈ A, (3:ℝ) := Finset.sum_congr rfl (fun t h => by simp [h3 t h])
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Exact signed codegree drift. The remaining spatial quantity is not
    the worst single-arm error, but the sum, over live wedges of a pair,
    of its two arms' deviations from global allowed incidence. -/
theorem actual_tracking_signed_drift (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge)
    (_hm : g.toFinset.Nonempty) (hA : (ordinaryChoices T g F).Nonempty) :
    trackedDrift T g F e =
      6*((allPairWedges T g e).card:ℝ)/(g.toFinset.card:ℝ) +
        signedArmCorrection T F g e / ((ordinaryChoices T g F).card:ℝ) := by
  classical
  let A := ordinaryChoices T g F
  let B := allPairWedges T g e
  let m := (g.toFinset.card : ℝ)
  let a := (A.card : ℝ)
  have ha : 0 < a := by
    change (0:ℝ) < ((ordinaryChoices T g F).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  let c := 3*a/m
  let R (t : Offer) := (ordinaryIncidence A (wedgeArm₁ e t) : ℝ) +
      (ordinaryIncidence A (wedgeArm₂ e t) : ℝ) - if t ∈ A then (1:ℝ) else 0
  have H := allPair_total_loss T g F e
  have hs : (∑ u ∈ A, trackedLoss T g e u) = ∑ t ∈ B, R t := by
    have H' := congrArg (fun n : ℕ => (n : ℝ)) H
    push_cast only [Nat.cast_sum] at H'
    refine H'.trans (Finset.sum_congr rfl ?_)
    intro t ht
    have hel : e ∈ t.edges := (Finset.mem_filter.mp ht).2.1
    have hs0 : wedgeArm₁ e t ∈ t.edges :=
      List.mem_toFinset.mp ((wedge_arms t e hel).1.symm ▸ (by simp))
    by_cases h : t ∈ A
    · have hI : 1 ≤ ordinaryIncidence A (wedgeArm₁ e t) :=
        Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨h,hs0⟩⟩
      have hIs : 1 ≤ ordinaryIncidence A (wedgeArm₁ e t) + ordinaryIncidence A (wedgeArm₂ e t) := by omega
      simp only [A] at h hIs
      simp only [R,A,h,ite_true, Nat.cast_sub hIs, Nat.cast_add, Nat.cast_one]
    · simp [R,A,h]
  have hc : (∑ t ∈ B, R t) = signedArmCorrection T F g e + (B.card:ℝ)*(2*c) := by
    change _ = (∑ t ∈ B, _ ) + (B.card:ℝ)*(2*c)
    have hh : (B.card:ℝ)*(2*c) = ∑ _ ∈ B, (2*c) := by rw [Finset.sum_const,nsmul_eq_mul]
    rw [hh,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [R,c,A,a,m]
    ring
  change (∑ u ∈ A, trackedLoss T g e u)/a =
    6*(B.card:ℝ)/m + signedArmCorrection T F g e/a
  rw [hs,hc]
  dsimp [c]
  field_simp [ha.ne']
  ring

end JSP960.RemovalTerminalLaw
