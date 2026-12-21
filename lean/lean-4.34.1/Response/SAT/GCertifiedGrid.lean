module

public import Response.SAT.GNodes
public import Response.SAT.GDiagonal
public import Response.SAT.GReference
@[expose] public section
open Real MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Box Rates Alive)
open SATModel.Boundary (rate_mem in_box)
open Horner (rootNode root_le_one)
variable {r D d s : ℝ} {P : Law} {j : ℕ}

def feeLine (j : ℕ) (D : ℝ) (f : ℕ → ℕ) :=
  interpolate j D (unscaled f (j+1)) (unscaled f j)

theorem line_nn (h : Cell (rootNode (j+1)) (rootNode j) D) (f : ℕ → ℕ) :
    0 ≤ feeLine j D f := by
  unfold feeLine interpolate unscaled
  have hl := h.left_pos
  have hr := h.right_pos
  positivity

theorem line_price (h : Cell (rootNode (j+1)) (rootNode j) D)
    {f : ℕ → ℕ} {a b p e y : ℝ}
    (h₀ : a ≤ unscaled f (j+1) + p) (h₁ : b ≤ unscaled f j + p)
    (hh : y ≤ interpolate j D a b + e) :
    y ≤ feeLine j D f + (p+e) := by
  unfold feeLine interpolate at *
  linarith only [hh,mul_le_mul_of_nonneg_left h₀ h.left_pos,mul_le_mul_of_nonneg_left h₁ h.right_pos,
    congrArg (· * p) h.weights]

def eBase : ℝ := 17*(0.0000302+0.0000187484375)
def ePair : ℝ := 110*(0.0000302+2*0.0000187484375)
def eDouble : ℝ := 93*(0.0000302+2*0.0000187484375)

theorem base_line (hd : d ∈ Rates) (hp : P ∈ Box) (he : scalar d P = P)
    (hj : j < 73) (h : Cell (rootNode (j+1)) (rootNode j) D) :
    priceZ (armPrior d P) false 1 D ≤ feeLine j D Diag.single + eBase := by
  rw [eBase,mul_add]
  refine line_price h (base_node Diag.certified hd hp (Nat.succ_le_of_lt hj))
    (base_node Diag.certified hd hp hj.le) ?_
  have hh := (abs_le.mp (h.cost_right (root_le_one j) hd hp he one_g one_g false)).2
  simp only [one_mul] at hh
  exact sub_le_iff_le_add'.mp hh

theorem pair_line (hd : d ∈ Rates) (hp : P ∈ Box) (he : scalar d P = P)
    (hj : j < 73) (h : Cell (rootNode (j+1)) (rootNode j) D)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    priceZ (armPrior d P) true r D + priceZ (armPrior d P) false 1 (r*D) ≤
    feeLine j D Diag.summed + ePair := by
  rw [show ePair = 110*(0.0000302+0.0000187484375) + 110*0.0000187484375 by norm_num [ePair]]
  refine line_price h (pair_node Diag.certified hd hp he (Nat.succ_le_of_lt hj) r hr)
    (pair_node Diag.certified hd hp he hj.le r hr) ?_
  have hl := (abs_le.mp (h.cost_right (root_le_one j) hd hp he hr one_g true)).2
  have hu := (abs_le.mp (h.cost_right (root_le_one j) hd hp he one_g hr false)).2
  simp only [one_mul,budgetZ,ite_true,Bool.false_eq_true,ite_false] at hl hu
  unfold interpolate gnode
  linarith only [hl,hu]

theorem double_line (hd : d ∈ Rates) (hp : P ∈ Box) (he : scalar d P = P)
    (hj : j < 73) (h : Cell (rootNode (j+1)) (rootNode j) D)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    priceZ (armPrior d P) true r (s*D) ≤ feeLine j D Diag.double + eDouble := by
  rw [show eDouble = 93*(0.0000302+0.0000187484375) + 93*0.0000187484375 by norm_num [eDouble]]
  refine line_price h (double_node Diag.certified hd hp he (Nat.succ_le_of_lt hj) hr hs)
    (double_node Diag.certified hd hp he hj.le hr hs) ?_
  exact sub_le_iff_le_add'.mp (abs_le.mp (h.cost_right (root_le_one j) hd hp he hr hs true)).2

theorem continuous_bound (jj : Fin 73)
    (h : Cell (rootNode (jj+1)) (rootNode jj) D) :
    feeLine jj D Diag.single + eBase + (0.44774*(feeLine jj D Diag.summed + ePair) +
    0.44774^2*(feeLine jj D Diag.double + eDouble)) ≤ 1.954*(√D * poly exactCap 400 (1-D)) := by
  have hm := Margin.continuous jj h.spos h.tpos h.st h.mean
  change interpolate jj D (Margin.leftTotal (jj+1)) (Margin.leftTotal jj) +
    (Margin.errorUnits:ℝ)/Horner.unit ≤ _ at hm
  have he : eBase + 0.44774*ePair + 0.44774^2*eDouble ≤
      (Margin.errorUnits:ℝ)/Horner.unit := by
    norm_num [eBase,ePair,eDouble,Margin.errorUnits,Horner.unit]
  unfold feeLine unscaled interpolate Margin.leftTotal at *
  linarith only [he,hm]

theorem priced_panel (hp : Alive P) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (i : Bool) (u v : UnitInterval) (hu : 0 < u.val) (hv : 0 < v.val) :
    panelCost P.toMeasure (splitFee D i) (u,v)*(12.80036*√D) =
      priceZ P i v.val (u.val*D) := by
  rw [priceZ,←scaled_price hp hD i u v hu hv]
  ring

theorem actual_grid (hd : d ∈ Rates) (hp : P ∈ Box) (he : scalar d P = P) :
    MovingGrid d P := by
  intro D hD
  obtain ⟨j,hj,h⟩ := node_find (i:=72) (node_cut.le.trans hD.1.le) hD.2
  have h₁ : D ∈ Set.Ioc (0:ℝ) 1 := ⟨h.dpos,hD.2⟩
  have hf : 0 < fullValue.val := zero_lt_one
  have ha := (arm_aux hd hp).1
  let U := 12.80036*√D
  have hu : 0 < U := mul_pos (by norm_num) (sqrt_pos.mpr h.dpos)
  let X := feeLine j D Diag.summed + ePair
  let Y := feeLine j D Diag.double + eDouble
  have hx : 0 ≤ X := add_nonneg (line_nn h _) (by norm_num [ePair])
  have hy : 0 ≤ Y := add_nonneg (line_nn h _) (by norm_num [eDouble])
  refine ⟨X/U,Y/U,div_nonneg hx hu.le,div_nonneg hy hu.le,?_,?_,?_⟩
  · intro r hr
    apply (le_div_iff₀ hu).mpr
    unfold U
    rw [add_mul,priced_panel ha h₁ false r fullValue hr hf,
      priced_panel ha h₁ true fullValue r hf hr]
    change priceZ (armPrior d P) false 1 (r.val*D) + priceZ (armPrior d P) true r.val (1*D) ≤ X
    rw [add_comm,one_mul]
    exact pair_line hd hp he (by omega) h ⟨hr,r.property.2⟩
  · rintro ⟨u,v⟩ hs hr
    apply (le_div_iff₀ hu).mpr
    unfold U
    rw [priced_panel ha h₁ true u v hs hr]
    exact double_line hd hp he (by omega) h ⟨hr,v.property.2⟩ ⟨hs,u.property.2⟩
  have hb := priced_panel ha h₁ false fullValue fullValue hf hf
  change panelCost (armPrior d P).toMeasure (splitFee D false) (fullValue,fullValue)*U =
    priceZ (armPrior d P) false 1 (1*D) at hb
  rw [one_mul] at hb
  have hh : panelCost (armPrior d P).toMeasure (splitFee D false) (fullValue,fullValue)*U +
      (0.44774*X + 0.44774^2*Y) ≤ 1.954*(√D * poly exactCap 400 (1-D)) := by
    rw [hb]
    exact (add_le_add_left (base_line hd hp he (by omega) h) _).trans
      (continuous_bound ⟨j,by omega⟩ h)
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr h.dpos)
  have hs := div_mul_cancel₀ X hu.ne'
  have ht := div_mul_cancel₀ Y hu.ne'
  unfold U at hh hs ht ⊢
  linarith only [hh,hs,ht]

theorem selected_grid : MovingGrid SATModel.Boundary.rate SATModel.Boundary.prior :=
  actual_grid rate_mem in_box SATModel.Boundary.stationary

theorem verified_prices {ν : ChannelLaw} (hn : Calibrated SATModel.Boundary.prior ν)
    (hk : kappa SATModel.Boundary.rate ν ≤ 0.74) :
    Reflection.Prices SATModel.Boundary.rate (End.full SATModel.Boundary.prior) ν :=
  Disk.Geo.priced_selected selected_grid hn hk

end Response.SAT.Frame
#print axioms Response.SAT.Frame.actual_grid
#print axioms Response.SAT.Frame.selected_grid
#print axioms Response.SAT.Frame.verified_prices
