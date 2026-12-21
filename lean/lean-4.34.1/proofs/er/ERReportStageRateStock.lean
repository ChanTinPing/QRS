module

public import ERReportStageSplice
public import ERReportOutwardFloor
public import ERReportStock
@[expose] public section

/-! Evaluate the rate that appears in the genuine-stage orbit splice
using exactly the old parent's inventories. The named-hole and outward
loss are sequential, so both remain relative to H/M. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z Y A S : Type} [Fintype Z] [Fintype A] [Fintype S]
    {rev : A → A} {m h H t : ℕ}
    (B : SingleStage rev Z Y S m h H) (R : Finset S) (r : S) (hr : r ∈ R)
    (e : Fin t ≃ SiblingSlots R r)

theorem actual_stage_per_symbol_stock (z : B.Prefix) (a : A) :
    (sewBlank B.hr (B.canonicalPrefix z)).stock a ≤ H := by
  let x : B.Hidden := ⟨z, B.canonicalPrefix z⟩
  let P := B.state x
  have le : P.stock a ≤ Fintype.card {i : S // P.Hole i} := by
    unfold Pairing.stock
    exact Fintype.card_le_of_injective (fun i : P.Supply a => ⟨i.val,i.property.2⟩)
      (fun i j e => Subtype.ext (congrArg (fun i : {x : S // P.Hole x} => i.val) e))
  exact le.trans_eq (B.holes_correct x)

private theorem rel_product {c z u δ τ : ℝ} (hτ : 0 ≤ τ)
    (h : |z-c| ≤ c*δ) (zPos : 0 ≤ z) (uBound : u ≤ 1) (drift : 1-u ≤ τ) :
    |z*u-c| ≤ c*(δ+(1+δ)*τ) := by
  have hv : |u-1| ≤ τ := by rw [abs_of_nonpos (sub_nonpos.mpr uBound),neg_sub]; exact drift
  have h₀ : z ≤ c*(1+δ) := by have := (abs_le.mp h).2; nlinarith
  refine (abs_sub_le _ z _).trans ?_
  rw [show z*u-z = z*(u-1) by ring,abs_mul,abs_of_nonneg zPos]
  have e := (mul_le_mul_of_nonneg_left hv zPos).trans
    (mul_le_mul_of_nonneg_right h₀ hτ)
  nlinarith only [e,h]

include hr e in
set_option maxHeartbeats 800000 in
theorem actual_stage_rate_of_stock (buffer : 1 ≤ h) (z : B.Prefix)
    (demandFloor : ∀ a, 2*t ≤ orbitDemand rev (requestCensus rev z.val.2) a)
    (p : A → ℝ) {p₀ ηN ηH L : ℝ} (hH : 0 < H) (hL : 0 < L) (hp : ∀ a, p₀ ≤ p a)
    (hη : ηN < p₀)
    (stockBand : ∀ a,
      |((sewBlank B.hr (B.canonicalPrefix z)).stock a:ℝ)/(H:ℝ)-p a| ≤ ηH)
    (slotBand : ∀ a, |(slotCount (B.words z.val.1) a:ℝ)/(Fintype.card S:ℝ)-p a| ≤ ηN)
    (slotFloor : ∀ a, L+1 ≤ (slotCount (B.words z.val.1) a:ℝ)) :
    let δ := (ηH+ηN)/(p₀-ηN)
    let τ := (t:ℝ)*(((H+t:ℕ):ℝ)/L)
    let c := (H:ℝ)/(Fintype.card S:ℝ)
    |stageRootRate B R r z-c| ≤ c * (δ+(1+δ)*τ) := by
  let w := B.words z.val.1
  let k := actualStageStock B R r z.val.1 (actualStageCount B R r e z)
  let stock := pinnedStock k (nominatedWord r w)
  have valid := actual_stage_stock_and_pool B R r hr e buffer z demandFloor
  have he : (sewBlank B.hr (B.canonicalPrefix z)).stock = stock := valid.1
  let _ : Nonempty S := ⟨r⟩
  let _ : Nonempty (Pool rev (keptWord R w)
      (fun a => demand rev (attachedWord R r w) a + k a)) := valid.2
  have ext : Nonempty (StagedExternal (rev := rev) (w := w) R r k) :=
    ⟨(stagedExternalEquiv R r hr k).symm (Classical.choice (nonemptyPinnedExternal B.hr k))⟩
  let _ : Nonempty (Pool rev w stock) := ⟨(Classical.choice ext).val⟩
  let _ : Nonempty (Pool rev w (pinnedStock k (nominatedWord r w))) :=
    ⟨(Classical.choice ext).val⟩
  let _ : Nonempty (RootedPhysical (rev := rev) (w := w) r k) :=
    ⟨⟨(Classical.choice ext).val,(Classical.choice ext).property.1⟩⟩
  let Q := Probe.uniform (Pool rev w stock)
  let named : Pool rev w stock → Prop := fun P => P.val.Hole r
  let out : Pool rev w stock → Prop := siblingsLeave R r k
  let N := prob Q (keep named)
  let V := prob (after Q (keep named)) (keep out)
  have rate : stageRootRate B R r z = N*V := by
    rw [← rootRate_two_visible Q named out]
    change avg (Probe.uniform (B.Injection z)) (fun d =>
      if visibleRoot R r (sewBlank B.hr d) then (1:ℝ) else 0) =
      (avg (Probe.uniform (Pool rev w stock)) (fun P => if visibleRoot R r P.val then (1:ℝ) else 0))
    have q := uniform_sewBlank B.hr (B.canonicalPrefix z)
      (fun P => if visibleRoot R r P.val then (1:ℝ) else 0)
    have uniformStock (j j' : A → ℕ) (h : j=j') [Nonempty (Pool rev w j)]
        [Nonempty (Pool rev w j')] :
        avg (Probe.uniform (Pool rev w j)) (fun P => if visibleRoot R r P.val then (1:ℝ) else 0) =
          avg (Probe.uniform (Pool rev w j')) (fun P => if visibleRoot R r P.val then (1:ℝ) else 0) := by
      subst j'
      rfl
    exact q.trans (uniformStock _ _ he)
  have hole : N = (stock (w r):ℝ)/(slotCount w (w r):ℝ) := one_hole_probability B.hr r
  have sibling_card : Fintype.card (SiblingSlots R r) = t :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin t)
  have k_le (a : A) : (k a:ℝ) ≤ (H:ℝ) := by
    have h : k a ≤ stock a := Nat.le_add_right _ _
    exact_mod_cast h.trans (by rw [← he]; exact actual_stage_per_symbol_stock B z a)
  have outside : 1-V ≤ (t:ℝ)*(((H+t:ℕ):ℝ)/L) := by
    have o := physical_after_named_outward_floor R r hr k B.hr hL k_le slotFloor
    rw [sibling_card] at o
    simpa only [Nat.cast_add] using o
  have stockBand' : |(stock (w r):ℝ)/(H:ℝ)-p (w r)| ≤ ηH := by
    rw [← he]
    exact stockBand (w r)
  have hnamed := (hole_stock_relative (M := Fintype.card S) (H := H)
      (N := slotCount w (w r)) (R := stock (w r)) (by positivity) (by positivity)
      hη (hp (w r)) (slotBand (w r)) stockBand').2
  rw [← hole] at hnamed
  dsimp only
  rw [rate]
  exact rel_product (by positivity)
    hnamed (Pins.mem _ _).1 (Pins.mem _ _).2 outside

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_stage_rate_of_stock
