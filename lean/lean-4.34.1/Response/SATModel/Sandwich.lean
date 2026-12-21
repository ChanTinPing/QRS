module

public import Response.SATModel.Coordinates
@[expose] public section

/-!
# The full sandwich in ordinary moment coordinates

All test lists may repeat observations. Only the real signed list
estimates are needed to extend to the full Hilbert space.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

abbrev Form := Space →L[ℝ] Space →L[ℝ] ℝ

structure Passive (K : Form) : Prop where
  symm (x y : Space) : K x y = K y x
  pos (x : Space) : 0 ≤ K x x
  cap (x : Space) : K x x ≤ ‖x‖^2

theorem Passive.cauchy {K : Form} (h : Passive K) (x y : Space) :
    (K x y)^2 ≤ K x x * K y y := by
  apply quadratic_price
  intro r
  have hm := h.pos (r • x + y)
  simp only [map_add,map_smul,_root_.smul_apply,smul_eq_mul,
    _root_.add_apply,h.symm y x] at hm
  linarith

theorem Passive.abs {K : Form} (h : Passive K) (x y : Space) :
    |K x y| ≤ ‖x‖*‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (h.cauchy x y).trans (mul_le_mul (h.cap x) (h.cap y) (h.pos y) (sq_nonneg _))

def kernel (k : UnitInterval → UnitInterval → ℝ) (s t : Probe) := k s.val t.val
def extend (k : UnitInterval → UnitInterval → ℝ) : Form := Bridge.lift atom (kernel k)

theorem hit_bill {ι : Type} [Fintype ι] (c : ι → ℝ) (x : ι → Probe) :
    bill (kernel hitCost) c x = ‖∑ i,c i • atom (x i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,bill,quad,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,atom_inner,kernel,mul_assoc,mul_left_comm]

theorem norm_comb (w : Probe →₀ ℝ) :
    bill (kernel hitCost) (fun i : w.support => w i) Subtype.val = ‖Bridge.combine atom w‖^2 := by
  rw [hit_bill,Bridge.combine,Finsupp.linearCombination_apply,Finsupp.sum,
    sum_coe_sort w.support (fun i => w i • atom i)]

structure Tested (k : UnitInterval → UnitInterval → ℝ) : Prop where
  symm : ∀ s t : Probe, kernel k s t = kernel k t s
  bound : ∀ {ι : Type} [Fintype ι] (c : ι → ℝ) (x : ι → UnitInterval),
    (∀ i, 0 < (x i).val) → 0 ≤ bill k c x ∧ bill k c x ≤ bill hitCost c x

variable {k m : UnitInterval → UnitInterval → ℝ} {d : ℝ} {P : Law}

theorem Tested.finite (h : Tested k) (w : Probe →₀ ℝ) :
    0 ≤ Bridge.form (kernel k) w w ∧ Bridge.form (kernel k) w w ≤ ‖Bridge.combine atom w‖^2 := by
  rw [Bridge.value_diag,← norm_comb]
  exact h.bound (fun i : w.support => w i) (fun i => i.val.val) (fun i => i.val.property)

theorem Tested.passive (h : Tested k) : Passive (extend k) :=
  ⟨Bridge.symmetry dense_atoms h.symm h.finite,
   fun x => (Bridge.order dense_atoms h.symm h.finite x).1,
   fun x => (Bridge.order dense_atoms h.symm h.finite x).2⟩

theorem Tested.atom_pair (h : Tested k) (p q : Probe) :
    extend k (atom p) (atom q) = k p.val q.val :=
  Bridge.atoms dense_atoms h.symm h.finite p q

theorem Tested.compare (hk : Tested k) (hm : Tested m)
    (hl : ∀ {ι : Type} [Fintype ι] (c : ι → ℝ) (x : ι → UnitInterval),
      (∀ i, 0 < (x i).val) → bill k c x ≤ bill m c x)
    (z : Space) : extend k z z ≤ extend m z z := by
  apply Bridge.compare dense_atoms hk.symm hm.symm _ z
  intro w
  refine ⟨(hk.finite w).1,?_,(hm.finite w).2⟩
  rw [Bridge.value_diag,Bridge.value_diag]
  exact hl (fun i : w.support => w i) (fun i => i.val.val) (fun i => i.val.property)

theorem envelope_tested : Tested ceiling := by
  refine ⟨fun s t => ceiling_symm s.val t.val,?_⟩
  intro ι inst v s hs
  have hx : ∀ i, Pos (tests s i) := fun i => axes_pos (hs i.1) i.2
  have h1 := remainder_nonneg (signed_zero v) hx
  have h2 := level_nonneg (c := signed v) hx
  have h3 := energy_nonneg (signed_zero v) hx (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  have h4 := energy_nonneg (signed_zero v) hx (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  simp only [energy,level,stencil_quad,stencil_one,stencil_zero (hs _) (hs _),
    stencil_tap (hs _) (hs _)] at h1 h2 h3 h4
  have hg : quad v (fun i j => ceiling (s i) (s j)) =
      0.16 * quad v (fun i j => hitCost (s i) (s j)) +
      0.84 * quad v (fun i j => evenCost (s i) (s j)) +
      0.16 * quad v (fun i j => linearCost (s i) (s j)) := by
    simp only [quad,ceiling,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  unfold bill
  rw [hg]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem response_tested (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d) :
    Tested (entry d P) :=
  ⟨fun p q => entry_symm hp hd p.property q.property,
    fun c _ hx => ⟨entry_pos hp hd c hx,entry_bound hp hd c hx⟩⟩

theorem sandwich (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713) (x : Space) :
    0 ≤ extend (entry d P) x x ∧ extend (entry d P) x x ≤ extend ceiling x x ∧
      extend ceiling x x ≤ ‖x‖^2 := by
  have hr := response_tested hp (le_trans (by norm_num) hd)
  exact ⟨hr.passive.pos _,hr.compare envelope_tested (fun c _ hx => entry_upper hp hd h₁ h₂ c hx) x,
    envelope_tested.passive.cap x⟩

#print axioms sandwich
end Response.SATModel.Field
