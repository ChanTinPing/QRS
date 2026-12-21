module

public import ZigzagPosMomLedger
public import ZigzagSparseEdgeCharge
@[expose] public section

/-! The slot field and a retained placement satisfy the hypotheses
of the single-term graph likelihood bounds. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem driftCap_nn (n : ℕ) : 0 ≤ driftCap n := by unfold driftCap;positivity

theorem Admitted.components (p : Admitted Z V P k) :
    let F := internal P \ Zigzag.holes Z
    rowsCost Z F ≤ costLimit n ∧ activatedDirt Z F ≤ costLimit n ∧
      extraCost Z (topFamily P c (Zigzag.holes Z)) F ≤ costLimit n := by
  intro F
  have rows : 0 ≤ rowsCost Z F := sum_nonneg fun _ _ => row_nn _ _
  have act : 0 ≤ activatedDirt Z F := sum_nonneg fun _ _ => dirty_nn _ _
  have extra := extra_nn Z (topFamily P c (Zigzag.holes Z)) F
  have pay : rowsCost Z F + activatedDirt Z F +
      extraCost Z (topFamily P c (Zigzag.holes Z)) F ≤ costLimit n := p.paid
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Admitted.forced (p : Admitted Z V P k) :
    ((internal P).card:ℝ) ≤ (n:ℝ)*((c+1:ℕ):ℝ)^2 := by
  exact_mod_cast internal_bound p.part p.count

theorem Admitted.slope (p : Admitted Z V P k) (h : Conditions n (c+1) η) :
    4*localT V.card (internal P).card ≤ driftCap n := by
  have count := p.room
  have ha := h.large
  have hb := h.fits
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have vp : 2 ≤ V.card := by omega
  have comp : (n:ℝ) ≤ 2*V.card := by exact_mod_cast (show n ≤ 2*V.card by omega)
  have sqs : (n:ℝ)^2 ≤ 16*(ER.pairs V.card).card := by
    nlinarith only [pow_le_pow_left₀ pos.le comp 2,pair_count_lower vp]
  have ep : (0:ℝ) < (ER.pairs V.card).card := by nlinarith
  refine le_trans ?_ h.field
  rw [localT,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_div_iff₀ ep pos]
  have h₁ := mul_le_mul_of_nonneg_right p.forced pos.le
  have h₂ := mul_le_mul_of_nonneg_right sqs (sq_nonneg ((c+1:ℕ):ℝ))
  nlinarith only [h₁,h₂,mul_nonneg (sq_nonneg ((c+1:ℕ):ℝ))
    (Nat.cast_nonneg (α:=ℝ) (ER.pairs V.card).card)]

theorem slotField_nn (V : Block n) (f : ℕ) (e : Fin n × Fin n) : 0 ≤ slotField V f e := by
  unfold slotField
  split
  · exact mul_nonneg (by norm_num) (localT_nonneg _ _)
  exact le_rfl

theorem Admitted.lim (p : Admitted Z V P k) (h : Conditions n (c+1) η) (e : Fin n × Fin n) :
    slotField V (internal P).card e ≤ driftCap n / 2 := by
  unfold slotField
  split <;> linarith only [p.slope h,driftCap_nn n]

theorem Admitted.add (p : Admitted Z V P k) (q : Admitted Z W Q l)
    (h : Conditions n (c+1) η) :
    Small (fun e => slotField V (internal P).card e + slotField W (internal Q).card e) (driftCap n) :=
  ⟨driftCap_nn n,fun _ => add_nonneg (slotField_nn ..) (slotField_nn ..),
   fun e => by linarith only [p.lim h e,q.lim h e],h.small,le_rfl⟩

theorem Admitted.valid (p : Admitted Z V P k) (h : Conditions n (c+1) η) :
    Valid Z (internal P) (slotField V (internal P).card) (driftCap n)
      (topFamily P c (Zigzag.holes Z)) :=
  ⟨internal_legal P,⟨driftCap_nn n,slotField_nn _ _,fun e =>
      (p.lim h e).trans (half_le_self (driftCap_nn n)),h.small,le_rfl⟩,
    topPack p.part (by have := h.large;omega) _,p.components.2.2.trans_lt h.cost⟩

#print axioms Admitted.valid

end Response.Zigzag.Replica.FibreRepair.Transition
