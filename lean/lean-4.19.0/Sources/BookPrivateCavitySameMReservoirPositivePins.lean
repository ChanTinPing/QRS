module

public import BookPrivateCavitySameMReservoirRowKernelRatio
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cappedRowStates (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ) : Finset (RowState V) :=
  Finset.univ.filter (fun X => twoRowsOkay F X.1 X.2 uv ∧ X.1.card≤d ∧ X.2.card≤d ∧
    X.1.card%2=parity ∧ X.2.card%2=parity)

noncomputable def cappedPinnedRows (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ)
    (J : RowState V) : Finset (RowState V) :=
  (cappedRowStates F uv d parity).filter (fun X => J.1⊆X.1 ∧ J.2⊆X.2)

theorem cappedRows_switch_closed (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ)
    (J X : RowState V) (hX : X∈cappedPinnedRows F uv d parity J)
    (pq : Option V × Option V) (hpq : pq∈rowSwitchPairs F uv J X) :
    rowSwitchOutput J X pq∈cappedRowStates F uv d parity := by
  obtain ⟨hX,hJ₁,hJ₂⟩ := Finset.mem_filter.mp hX
  obtain ⟨hXok,hC₁,hC₂,hP₁,hP₂⟩ := (Finset.mem_filter.mp hX).2
  obtain ⟨hY₁,hY₂,hYP₁,hYP₂,_⟩ := rowSwitchOutput_size_parity F uv J X pq hJ₁ hJ₂ hpq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowSwitchOutput_good F uv J X pq hXok hpq,
    hY₁.trans hC₁,hY₂.trans hC₂,hYP₁.trans hP₁,hYP₂.trans hP₂⟩

theorem capped_row_opts (F : Finset (Sym2 V)) (uv : Bool) (d r : ℕ) (I T J : Finset V)
    (hI : I.card≤d) (hT : T.card≤d) (hJ : J⊆I)
    (hDeg : ∀v,(frozenNeighborhood F v).card≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) :
    r+1≤(JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F) I (if uv then T else ∅) J).card := by
  have h := JSP960.BookPrivateCavity.SameM.placeboOpts_coverage
    (frozenNeighborhood F) I (if uv then T else ∅) J d (fun v _ => hDeg v)
  have hm : I.card*d≤d*d := Nat.mul_le_mul_right _ hI
  have hT' : (if uv then T else (∅:Finset V)).card≤d := by cases uv <;> simp_all
  have hJ' := (Finset.card_le_card hJ).trans hI
  omega

theorem capped_row_forward_scaled (F : Finset (Sym2 V)) (uv : Bool) (d parity r : ℕ)
    (J X : RowState V) (γ : ℝ) (hγ : 0<γ) (hγ₁ : γ≤1)
    (hr : γ*(d:ℝ)^2≤r) (hDeg : ∀v,(frozenNeighborhood F v).card≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hX : X∈cappedPinnedRows F uv d parity J) :
    γ^2*(d:ℝ)^(2*rowSwitchAdded J)≤
      (((cappedRowStates F uv d parity).filter (actualRowSwitchRel F uv J X · = true)).card:ℝ) := by
  obtain ⟨hX',hJ₁,hJ₂⟩ := Finset.mem_filter.mp hX
  obtain ⟨_,hC₁,hC₂,_,_⟩ := (Finset.mem_filter.mp hX').2
  have hh := actualRowSwitch_forward F uv J X (cappedRowStates F uv d parity) r
    (capped_row_opts F uv d r X.1 X.2 J.1 hC₁ hC₂ hJ₁ hDeg hRoom)
    (capped_row_opts F uv d r X.2 X.1 J.2 hC₂ hC₁ hJ₂ hDeg hRoom)
    (fun pq hpq => cappedRows_switch_closed F uv d parity J X hX pq hpq)
  have hR := pow_le_pow_left₀ (show 0≤γ*(d:ℝ)^2 by positivity) hr (rowSwitchAdded J)
  have hγp : γ^2≤γ^rowSwitchAdded J := by
    have hA : rowSwitchAdded J=0 ∨ rowSwitchAdded J=1 ∨ rowSwitchAdded J=2 := by
      unfold rowSwitchAdded
      omega
    rcases hA with h|h|h <;> rw [h]
    · exact pow_le_one₀ hγ.le hγ₁
    · rw [pow_one]
      nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hγ₁)]
  calc
    _ ≤ γ^rowSwitchAdded J*(d:ℝ)^(2*rowSwitchAdded J) :=
      mul_le_mul_of_nonneg_right hγp (by positivity)
    _ ≤ (r:ℝ)^rowSwitchAdded J := by simpa only [mul_pow,pow_mul] using hR
    _ ≤ _ := by exact_mod_cast hh

theorem actual_capped_positive_pins (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool)
    (M d parity r : ℕ) (J : RowState V) (z γ c₀ : ℝ) (hd : 0<d)
    (hz : 0<z) (hzCap : (d:ℝ)*z≤1) (hγ : 0<γ) (hγ₁ : γ≤1)
    (hc₀ : 0<c₀) (hc₀₁ : c₀≤1) (hc₀z : c₀≤(d:ℝ)*z)
    (hr : γ*(d:ℝ)^2≤r) (hDeg : ∀v,(frozenNeighborhood F v).card≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V)
    (hWeight : ∀ X∈cappedPinnedRows F uv d parity J,∀ Y∈cappedRowStates F uv d parity,
      actualRowSwitchRel F uv J X Y=true →
      rowWeight F R p uv M X≤
        (2*Real.exp (4*d*z))*z^(J.1.card+J.2.card-rowSwitchAdded J)*rowWeight F R p uv M Y) :
    (∑ X∈cappedPinnedRows F uv d parity J,rowWeight F R p uv M X) ≤
      (2*Real.exp 4/(γ^2*c₀^2))*z^(J.1.card+J.2.card)*
        (∑ Y∈cappedRowStates F uv d parity,rowWeight F R p uv M Y) := by
  let All := cappedRowStates F uv d parity
  let Bad := cappedPinnedRows F uv d parity J
  let a := rowSwitchAdded J
  have hA₂ : a≤2 := by dsimp [a,rowSwitchAdded]; omega
  have hA : a≤J.1.card+J.2.card := Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)
  have hO (X : RowState V) (hX : X∈Bad) :
      γ^2*(d:ℝ)^(2*a)≤((All.filter (actualRowSwitchRel F uv J X · = true)).card:ℝ) :=
    capped_row_forward_scaled F uv d parity r J X γ hγ hγ₁ hr hDeg hRoom hX
  have hI (Y : RowState V) (hY : Y∈All) :
      ((Bad.filter (actualRowSwitchRel F uv J · Y = true)).card:ℝ)≤1*(d:ℝ)^a := by
    obtain ⟨_,hY₁,hY₂,_,_⟩ := (Finset.mem_filter.mp hY).2
    rw [one_mul]
    exact_mod_cast actualRowSwitch_reverse F uv J Y Bad d hY₁ hY₂
      (fun X hX => (Finset.mem_filter.mp hX).2)
  have hh := JSP960.BookPrivateCavity.SameM.positive_pin_weighted_switching_uniform_two
    Bad All (actualRowSwitchRel F uv J) (rowWeight F R p uv M) (rowWeight F R p uv M)
    d z c₀ (γ^2) 1 (2*Real.exp (4*d*z)) (J.1.card+J.2.card) a
    (by exact_mod_cast hd) hz hc₀ hc₀₁ hc₀z (by positivity) (by norm_num) (by positivity) hA hA₂
    (by intros; unfold rowWeight; positivity) (by intros; unfold rowWeight; positivity)
    hO hI hWeight
  rw [mul_one] at hh
  refine hh.trans ?_
  have hExp : Real.exp (4*d*z)≤Real.exp 4 := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
       (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity)) (pow_nonneg hz.le _))
    (Finset.sum_nonneg (fun _ _ => by unfold rowWeight; positivity))

end JSP960.BookPrivateCavity.SameM.Reservoir

