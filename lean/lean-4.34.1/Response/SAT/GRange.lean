module

public import Response.SAT.GRadial
public import Response.SAT.GMini
public import Response.SAT.GMargin
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive Box Rates arm_warning)
open SATModel.Field.Mesh (uniform_arm verified_accurate)
open Horner (rootNode root_step root_pos root_le_one)
variable {r D d k : ℝ} {P : Law}

def gnode (j : ℕ) : ℝ := rootNode j ^ 2

theorem node_eq (j : ℕ) : gnode j = (31/32:ℝ)^(2*j) := by
  rw [gnode,Horner.rootNode,mul_comm,pow_mul]

theorem node_prod (i j : ℕ) : gnode i * gnode j = gnode (i+j) := by
  simp only [gnode,Horner.rootNode,pow_add,mul_pow]

theorem node_zero : gnode 0 = 1 := by norm_num [gnode,Horner.rootNode]

theorem node_mem (i : ℕ) : gnode i ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨sq_pos_of_pos (root_pos i),by unfold gnode;nlinarith only [root_pos i,root_le_one i]⟩

theorem node_mono : Antitone gnode := by
  exact fun _ _ h => by
    rw [node_eq,node_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left 2 h)

theorem node_find {i : ℕ} (hi : gnode (i+1) ≤ r) (hr : r ≤ 1) :
    ∃ j ≤ i, Cell (rootNode (j+1)) (rootNode j) r := by
  induction i with
  | zero => exact ⟨0, le_rfl, root_pos 0,root_step 0,hi,show r ≤ gnode 0 from hr.trans_eq node_zero.symm⟩
  | succ i ih =>
    rcases le_total r (gnode (i+1)) with h|h
    · exact ⟨i+1,le_rfl,root_pos _,root_step _,hi,h⟩
    obtain ⟨j,hj,hc⟩ := ih h
    exact ⟨j,Nat.le_succ_of_le hj,hc⟩

theorem node_cut : gnode 73 < 0.01 := by norm_num [gnode,Horner.rootNode]
theorem node_tail : 12.80036*(1.97*(0.31*(rootNode 201 / rootNode 73))) ≤ 0.15 := by
  norm_num [Horner.rootNode]

theorem tiny_left (hp : Alive P) (hm : SATModel.moment P 1 ≤ 0.31)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hs : r ≤ gnode 201) (hl : gnode 73 ≤ D) (i : Bool) :
    priceZ P i r D ≤ 0.15 := by
  apply (price_ceiling hp hr hD i).trans
  rw [Z_swap]
  refine le_trans ?_ node_tail
  have h₁ := sqrt_le_sqrt hs
  have h₂ := sqrt_le_sqrt hl
  rw [gnode,sqrt_sq (root_pos _).le] at h₁
  rw [gnode,sqrt_sq (root_pos _).le] at h₂
  have ratio_le (x y : ℝ) (j k : ℕ) (hx : x ≤ rootNode j) (hy : rootNode k ≤ y) :
      x / y ≤ rootNode j / rootNode k :=
    div_le_div₀ (le_of_lt (root_pos j)) hx (root_pos k) hy
  have ht := ratio_le (√r) (√D) 201 73 h₁ h₂
  linarith only [Z_tail hp hm hD hr, ht]

theorem tiny_right (hp : Alive P) (hm : SATModel.moment P 1 ≤ 0.31)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hs : r ≤ gnode 201) (i : Bool) :
    priceZ P i 1 (r*D) ≤ 0.15 := by
  have h : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  apply (price_ceiling hp h (prod_pos hr hD) i).trans
  refine le_trans ?_ node_tail
  have h₁ := sqrt_le_sqrt ((mul_le_of_le_one_right hr.1.le hD.2).trans hs)
  rw [gnode,sqrt_sq (root_pos _).le] at h₁
  have h₂ : rootNode 73 ≤ √1 := by rw [sqrt_one]; exact root_le_one _
  have ratio_le (x y : ℝ) (j k : ℕ) (hx : x ≤ rootNode j) (hy : rootNode k ≤ y) :
      x / y ≤ rootNode j / rootNode k :=
    div_le_div₀ (le_of_lt (root_pos j)) hx (root_pos k) hy
  have ht := ratio_le (√(r*D)) (√1) 201 73 h₁ h₂
  linarith only [Z_tail hp hm h (prod_pos hr hD),ht]

def interpolate (i : ℕ) (r a b : ℝ) :=
  Cell.left (rootNode (i+1)) (rootNode i) r * a +
  Cell.right (rootNode (i+1)) (rootNode i) r * b

theorem interpolate_le {i : ℕ} (h : Cell (rootNode (i+1)) (rootNode i) r)
    {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : interpolate i r a b ≤ c := by
  unfold interpolate
  linarith only [mul_le_mul_of_nonneg_left ha h.left_pos,mul_le_mul_of_nonneg_left hb h.right_pos,
    congrArg (· * c) h.weights]

theorem segment_bound {F : ℝ → ℝ} {b e : ℝ}
    (hb : 0.30 ≤ b) (he : 0 ≤ e)
    (tail : ∀ r ∈ Set.Ioc (0:ℝ) 1, r ≤ gnode 201 → F r ≤ 0.30)
    (nodes : ∀ i ≤ 201, F (gnode i) ≤ b)
    (segment : ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ i : ℕ, Cell (rootNode (i+1)) (rootNode i) r →
      F r ≤ interpolate i r (F (gnode (i+1))) (F (gnode i)) + e) :
    ∀ r ∈ Set.Ioc (0:ℝ) 1, F r ≤ b + e := by
  intro r hr
  rcases le_total r (gnode 201) with h|h
  · linarith only [tail r hr h,hb,he]
  obtain ⟨i,hi,hc⟩ := node_find (i:=200) h hr.2
  exact (segment r hr i hc).trans (add_le_add_left
    (interpolate_le hc (nodes (i+1) (by omega)) (nodes i (by omega))) _)

/-- Only values at *finite* pairs of nodes, using the 11-atom law. -/
structure GridTable : Prop where
  base : ∀ j ≤ 73, priceZ mini false 1 (gnode j) ≤ (Diag.single j : ℝ) / Horner.unit
  pair : ∀ j ≤ 73, ∀ i ≤ 201, priceZ mini true (gnode i) (gnode j) +
    priceZ mini false 1 (gnode (i+j)) ≤ (Diag.summed j : ℝ) / Horner.unit
  front : ∀ j ≤ 73, ∀ i ≤ 201, priceZ mini true (gnode i) (gnode j) ≤
    (Diag.double j : ℝ) / Horner.unit
  rim : ∀ j ≤ 73, ∀ i ≤ 201, priceZ mini true 1 (gnode (i+j)) ≤
    (Diag.double j : ℝ) / Horner.unit

def unscaled (f : ℕ → ℕ) (i : ℕ) : ℝ := (f i : ℝ) / Horner.unit

theorem unscaled_floor {j : ℕ} (hj : j ≤ 73) :
    0.30 ≤ unscaled Diag.summed j ∧ 0.30 ≤ unscaled Diag.double j := by
  have h := Diag.floor_nat ⟨j,by omega⟩
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr h.2
  change ((3000000000:ℕ) : ℝ) ≤ (Diag.summed j : ℝ) at h₁
  change ((3000000000:ℕ) : ℝ) ≤ (Diag.double j : ℝ) at h₂
  push_cast at h₁ h₂
  unfold unscaled Horner.unit
  push_cast
  constructor <;> linarith only [h₁,h₂]

theorem radial_end (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hs : k ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) {b : ℝ}
    (hh : ∀ u ∈ Set.Ioc (0:ℝ) 1, priceZ P true u D ≤ b)
    (hg : ∀ u ∈ Set.Ioc (0:ℝ) 1, priceZ P true 1 (u*D) ≤ b) :
    priceZ P true r (k*D) ≤ b := by
  have h : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have hk := prod_pos hs hD
  rcases le_total r k with hc|hc
  · have hw : 1 ≤ k⁻¹ := one_le_inv₀ hs.1 |>.mpr hs.2
    have hu : k⁻¹*r ∈ Set.Ioc (0:ℝ) 1 := ⟨mul_pos (inv_pos.mpr hs.1) hr.1,
      (inv_mul_le_iff₀ hs.1).mpr (by simpa only [mul_one] using hc)⟩
    have he : k⁻¹*(k*D) = D := inv_mul_cancel_left₀ hs.1.ne' _
    have hz := price_radial hp hr hk hw hu (he.symm ▸ hD : k⁻¹*(k*D) ∈ Set.Ioc (0:ℝ) 1) true
    rw [he] at hz
    exact hz.trans (hh _ hu)
  have hw : 1 ≤ r⁻¹ := one_le_inv₀ hr.1 |>.mpr hr.2
  have hu : r⁻¹*k ∈ Set.Ioc (0:ℝ) 1 := ⟨mul_pos (inv_pos.mpr hr.1) hs.1,
    (inv_mul_le_iff₀ hr.1).mpr (by simpa only [mul_one] using hc)⟩
  have ht : r⁻¹*r ∈ Set.Ioc (0:ℝ) 1 := by rw [inv_mul_cancel₀ hr.1.ne'];exact h
  have hz := price_radial hp hr hk hw ht
    (show r⁻¹*(k*D) ∈ Set.Ioc (0:ℝ) 1 by rw [←mul_assoc];exact prod_pos hu hD) true
  rw [inv_mul_cancel₀ hr.1.ne',←mul_assoc] at hz
  exact hz.trans (hg _ hu)

end Response.SAT.Frame
#print axioms Response.SAT.Frame.radial_end
#print axioms Response.SAT.Frame.segment_bound
#print axioms Response.SAT.Frame.tiny_left
#print axioms Response.SAT.Frame.tiny_right
