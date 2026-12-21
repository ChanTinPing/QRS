module

public import SATEnergyFiniteFormulaClock
public import SATEnergyFactoryWordRepair
public import SATEnergyOwnerCollision
@[expose] public section

/-!
# The finite factory's failure bill is a uniform active clause report

Only completely matched clauses are active. An arbitrary completion
provides a total port array but never enters the clock as an active
clause. The deterministic program is a single assignment tested by
the actual visible optimum, including on a rejected tape.
-/
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {α : ℝ} (F : PaperFactory α)

def factoryWithClock (t : ℕ) (w : FactoryPhysical F t)
    (hard : Fin (PhysicalN F t) → Option Bool) (row : Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
    (fallback : Assignment (PhysicalN F t)) : RepairClockInput (Fin (PhysicalN F t)) (Fin (PhysicalM F t)) :=
  { formulaClockInput (wordFactoryFormula F t w) hard row fallback with
    active := fun i => ∀ j,(i,j) ∉ (factoryPhysicalOpen F t w).1.val }

theorem visible_eq_capped_active (t : ℕ) (w : FactoryPhysical F t)
    (hard : Fin (PhysicalN F t) → Option Bool) (row : Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
    (fallback : Assignment (PhysicalN F t)) (caps : List ℕ) :
    let W := factoryWithClock F t w hard row fallback
    visible (physicalInventory F t w) (factoryPhysicalOpen F t w) (W.assign caps) =
      (univ.filter fun i => W.active i ∧
        ∀ j,W.assign caps (W.port i j).1 ≠ (W.port i j).2).card := by
  dsimp only
  unfold visible
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  let v := physicalInventory F t w
  let P := factoryPhysicalOpen F t w
  let e := factoryChosenCompletion F t w
  let W := factoryWithClock F t w hard row fallback
  change (∀ j, ∃ hj : (i,j) ∉ P.1.val, W.assign caps (v (P.2 ⟨(i,j),hj⟩)).1 ≠
    (v (P.2 ⟨(i,j),hj⟩)).2) ↔
      (∀ j,(i,j) ∉ P.1.val) ∧ ∀ j,W.assign caps (v (e.val (i,j))).1 ≠ (v (e.val (i,j))).2
  constructor
  · intro h
    refine ⟨fun j => (h j).1,fun j => ?_⟩
    obtain ⟨hj,hv⟩ := h j
    rwa [restrict_eq P e ⟨(i,j),hj⟩]
  · rintro ⟨h,hb⟩ j
    refine ⟨h j,?_⟩
    rw [← restrict_eq P e ⟨(i,j),h j⟩]
    exact hb j

section Rooted
variable (t : ℕ) [NeZero (PhysicalM F t)]
variable (hard : FactoryPhysical F t → Fin (PhysicalN F t) → Option Bool)
variable (row : FactoryPhysical F t → Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
variable (fallback : FactoryPhysical F t → Assignment (PhysicalN F t))

def factoryRootFailure (caps : List ℕ) (w : FactoryPhysical F t) (i : Fin (PhysicalM F t)) : ℝ :=
  let W := factoryWithClock F t w (hard w) (row w) (fallback w)
  if W.active i ∧ ∀ j,W.assign caps (W.port i j).1 ≠ (W.port i j).2 then 1 else 0

theorem actual_repairs_le_root_failure (caps : List ℕ) :
    F.repairs t ≤ F.ratio t * Probe.avg (factoryPhysicalLaw F t) (fun w =>
      Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t hard row fallback caps w)) := by
  have key (w : FactoryPhysical F t) :
      (factoryOpenOpt F t w : ℝ) ≤ (PhysicalM F t : ℝ) *
        Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t hard row fallback caps w) := by
    let W := factoryWithClock F t w (hard w) (row w) (fallback w)
    have h := openOpt_le (physicalInventory F t w) (factoryPhysicalOpen F t w) (W.assign caps)
    rw [visible_eq_capped_active] at h
    unfold factoryRootFailure
    rw [uniform_indicator_mass,Fintype.card_fin,mul_div_cancel₀]
    · exact Nat.cast_le.mpr h
    · exact Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [actual_repairs_eq_average]
  have h := Probe.mono (factoryPhysicalLaw F t) key
  rw [Probe.scale] at h
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  unfold PaperFactory.ratio
  change ((PhysicalM F t : ℝ) * _) / (PhysicalN F t : ℝ) = _
  ring

end Rooted

theorem actual_repairs_eventual_of_root_failure (hα : 0<α) {ε : ℝ}
    (hard : ∀ t,FactoryPhysical F t → Fin (PhysicalN F t) → Option Bool)
    (row : ∀ t,FactoryPhysical F t → Fin (PhysicalN F t) → ℕ → Option Bool × Bool)
    (fallback : ∀ t,FactoryPhysical F t → Assignment (PhysicalN F t))
    (caps : List ℕ)
    (hr : ∀ᶠ t : ℕ in atTop, ∃ hM : NeZero (PhysicalM F t),
      let := hM
      Probe.avg (factoryPhysicalLaw F t) (fun w =>
        Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t (hard t) (row t) (fallback t) caps w))
        ≤ ε/(α+1)) :
    ∀ᶠ t : ℕ in atTop,F.repairs t ≤ ε := by
  have hratio := (F.density hα).eventually_lt_const (show α < α+1 by linarith)
  filter_upwards [hr,hratio] with t ht ha
  rcases ht with ⟨hM,ht⟩
  let := hM
  let a := Probe.avg (factoryPhysicalLaw F t) (fun w =>
    Probe.avg (Probe.uniform (Fin (PhysicalM F t))) (factoryRootFailure F t (hard t) (row t) (fallback t) caps w))
  have h₀ : 0≤a := by
    exact Probe.nonneg _ (fun w => Probe.nonneg _ (fun i => by dsimp [factoryRootFailure]; split_ifs <;> norm_num))
  have hε : 0<α+1 := by linarith
  calc
    F.repairs t ≤ F.ratio t*a := actual_repairs_le_root_failure F t (hard t) (row t) (fallback t) caps
    _ ≤ (α+1)*a := mul_le_mul_of_nonneg_right (le_of_lt ha) h₀
    _ ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hε).mp ht


#print axioms visible_eq_capped_active
#print axioms actual_repairs_le_root_failure
#print axioms actual_repairs_eventual_of_root_failure
end Response.SATModel.EnergyBridge
