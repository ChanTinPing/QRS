module

public import SATEnergyRepeatCount
public import SATEnergyMacroInventory
@[expose] public section

/-!
# The repeated-name term under the actual unconditioned PaperFactory

Only a uniform upper bound on the true inventory degree is supplied.
For the actual good tape, baseline macro concentration supplies the
class floor and exact fit; every other tape is paid at its actual
probability, without changing the public tag law.
-/
-- Allow normalization of the fixed powers up to 400 without an exponent warning.
set_option exponentiation.threshold 512

noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
open Finset Filter Response.ER Response.SATGraph
open Response.SATGraph.Bipartite Response.SATGraph.Slate

variable {α : ℝ} (F : PaperFactory α)

abbrev FactoryRawPool (t : ℕ) (z : FactoryRawTape F t) :=
  PhysicalPool (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) z

def factoryRepeatCount (t : ℕ) (w : FactoryPhysical F t) : ℕ :=
  formulaRepeats (wordFactoryFormula F t w)

def boundedFactoryInventory (D : ℕ) : Prop :=
  ∀ t (u : F.Tag t) (x : Fin (PhysicalN F t)),
    (Finset.univ.filter (fun r : Ports (PhysicalM F t) => (F.assign t u r).1 = x)).card ≤ D

def actualRepeatRate (t D : ℕ) : ℝ :=
  9*((↑(t^300:ℕ):ℝ)/((↑(t^390:ℕ):ℝ)-2)
    + (2+(max 1 D:ℕ))/(↑(t^390:ℕ):ℝ))

set_option exponentiation.threshold 512 in
theorem reservoir_gap {t : ℕ} (ht : 32 ≤ (t:ℝ)) : t^300+2 < t^390 := by
  have ht₀ : 32 ≤ t := by exact_mod_cast ht
  have hm := Nat.pow_le_pow_right (show 0 < t by omega) (show 300 ≤ 389 by decide)
  have hh : t ≤ t^389 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < t by omega) (show 1 ≤ 389 by decide)
  have h₂ : 2*t^389 ≤ t^390 := by
    calc
      2*t^389 = t^389*2 := Nat.mul_comm _ _
      _ ≤ t^389*t := Nat.mul_le_mul_left (t^389) (by omega)
      _ = t^390 := (pow_succ t 389).symm
  have h2lt : 2 < t := by omega
  exact (Nat.add_lt_add_of_le_of_lt hm (h2lt.trans_le hh)).trans_le (by simpa only [two_mul] using h₂)

theorem factoryBounded_from_macro (D : ℕ) {p : ℕ} (v : Inventory p F.u)
    (hα : 0 < α) (hfit : (p:ℝ)*α ≤ F.u)
    (hassign : ∀ t x, F.assign t x =
      repeatedInventory (repeat_fits_population hα p F.u t hfit) v)
    (hD : ∀ x : Fin p, (Finset.univ.filter (fun j : Ports F.u => (v j).1 = x)).card ≤ D) :
    boundedFactoryInventory F D := by
  intro t x a
  rw [hassign]
  let k := t^400
  let names := macroNames (repeat_fits_population hα p F.u t hfit)
  let ports := macroPorts k F.u
  change (Finset.univ.filter (fun j : Ports (k*F.u) =>
      (macroLiterals v names (ports.symm j)).1 = a)).card ≤ _
  by_cases h : ∃ y, names y = a
  · obtain ⟨⟨b,y⟩,hb⟩ := h
    rw [← hb]
    have he (s : Ports (k*F.u)) (hs : (macroLiterals v names (ports.symm s)).1 = names (b,y)) :
        (ports.symm s).1 = b ∧ (v (ports.symm s).2).1 = y :=
      Prod.ext_iff.mp (names.injective hs)
    refine (Finset.card_le_card_of_injOn (fun s => (ports.symm s).2)
        (fun s hs => ?_) ?_).trans (hD y)
    · exact mem_filter.mpr ⟨mem_univ _,(he s (mem_filter.mp hs).2).2⟩
    · intro a ha b' hb' hkey
      have e1 := (he a (mem_filter.mp ha).2).1
      have e2 := (he b' (mem_filter.mp hb').2).1
      exact ports.symm.injective (Prod.ext (e1.trans e2.symm) hkey)
  · have he : (Finset.univ.filter (fun j : Ports (k*F.u) =>
          (macroLiterals v names (ports.symm j)).1 = a)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h ⟨((ports.symm j).1,(v (ports.symm j).2).1),(mem_filter.mp hj).2⟩
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 1300000 in
theorem factory_tape_repeat_charge (t D : ℕ) (W : Garden.Window.Natural F.sampler t)
    (hD : boundedFactoryInventory F D) (z : FactoryRawTape F t) (hz : actualBandTape F t z) :
    Probe.avg (Probe.uniform (FactoryRawPool F t z)) (fun Q =>
      (factoryRepeatCount F t ⟨z,Q⟩:ℝ)) ≤
      (↑(t^300:ℕ):ℝ) + (PhysicalM F t:ℝ)*actualRepeatRate t D := by
  let _ : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
  let μ := Probe.uniform (FactoryRawPool F t z)
  let I := FactorySlots F t
  let rename := layout3 (t^400) F.u
  let v := F.assign t (F.sampler.tag ∘ z.1)
  let l := book (n := t^400) F.sampler.left z.1
  let r := book (n := t^400) F.sampler.right z.1
  let stock := ((deck l r).deal (pile z.2) (compatible _ _)).stock
  have hzFit := actualBand_fit F t W z hz
  have hgood (Q : FactoryRawPool F t z) :
      exhibit (physicalBaseGraph (book (n := t^400) F.sampler.left)
        (book (n := t^400) F.sampler.right) (h := t^300) ⟨z,Q⟩) =
        Bipartite.visible l r Q.val :=
    factoryPhysical_fitted F t ⟨z,Q⟩ hzFit
  have hbudget (Q : FactoryRawPool F t z) :
      (factoryRepeatCount F t ⟨z,Q⟩:ℝ) ≤
      (↑(t^300:ℕ):ℝ) + ∑ i, actualClausePairScore rename v Q i := by
    exact formulaRepeats_le_physical rename v Q _ (hgood Q) (factoryChosenCompletion F t ⟨z,Q⟩)
  have hs := Probe.mono μ hbudget
  rw [Probe.add,Probe.avg_const,Probe.avg_sum] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  have hgap := reservoir_gap (by
    unfold Garden.Window.Natural at W
    exact W.big)
  have hH (b : I) : stock (col l r (Sum.inl b)) ≤ t^300 := by
    let Q := Classical.choice (inferInstance : Nonempty (FactoryRawPool F t z))
    have he : Q.val.stock = stock := Q.property
    rw [← congrFun he (col l r (Sum.inl b))]
    exact left_stock_le_open_holes l r Q.val _ (hgood Q) (l b)
  have hc (b : I) : t^390 ≤ Fintype.card (AllColour (col l r) (col l r (Sum.inl b))) := by
    exact (actualBand_colour_floor F t W z hz (col l r (Sum.inl b))).trans_eq (card_same_fintype _ _)
  have hc' (b : I) : t^390 ≤ Fintype.card (FullOpposite flip (col l r) (Sum.inl b)) := by
    exact (actualBand_colour_floor F t W z hz (flip (col l r (Sum.inl b)))).trans_eq (card_same_fintype _ _)
  have hdeg (a : Fin (PhysicalN F t)) :
      (Finset.univ.filter (fun j : I => (v (rename j)).1 = a)).card ≤ D := by
    refine le_trans ?_ (hD t (F.sampler.tag ∘ z.1) a)
    refine Finset.card_le_card_of_injOn rename (fun j hj => ?_) rename.injective.injOn
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  exact (Finset.sum_le_sum (g := fun _ => actualRepeatRate t D) (fun i _ =>
    average_clause_pair_score rename v l r stock (t^390) (t^300) D hgap i hH hc hc' hdeg)).trans_eq
      (by simp)

set_option maxHeartbeats 900000 in
theorem factory_actual_repeat_charge (t D : ℕ) (W : Garden.Window.Natural F.sampler t)
    (hD : boundedFactoryInventory F D) :
    Probe.avg (factoryPhysicalLaw F t) (fun w => (factoryRepeatCount F t w:ℝ)) ≤
      (↑(t^300:ℕ):ℝ) + (PhysicalM F t:ℝ) *
      (actualRepeatRate t D + bad (factoryRawTapeLaw F t) (actualBandTape F t)) := by
  let T := factoryRawTapeLaw F t
  let M := (PhysicalM F t:ℝ)
  let E := (↑(t^300:ℕ):ℝ) + M*actualRepeatRate t D
  let f := fun z : FactoryRawTape F t =>
    Probe.avg (Probe.uniform (FactoryRawPool F t z)) (fun Q => (factoryRepeatCount F t ⟨z,Q⟩:ℝ))
  have hE : 0 ≤ E := by
    unfold E M actualRepeatRate
    have ht : (2:ℝ)<↑(t^390:ℕ) := by
      apply Nat.cast_lt.mpr
      exact (lt_of_le_of_lt (Nat.le_add_left _ _) (reservoir_gap (by
        unfold Garden.Window.Natural at W; exact W.big)))
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (add_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht.le))
        (by positivity))))
  have hb := Probe.mono T (f := f)
    (g := fun z => E+M*(if actualBandTape F t z then 0 else 1)) fun z => by
    by_cases hz : actualBandTape F t z
    · simp only [hz,ite_true,mul_zero,add_zero]
      exact factory_tape_repeat_charge F t D W hD z hz
    · simp only [hz,ite_false,mul_one]
      have hcount (Q : FactoryRawPool F t z) : (factoryRepeatCount F t ⟨z,Q⟩:ℝ) ≤ M := by
        apply Nat.cast_le.mpr
        unfold factoryRepeatCount formulaRepeats
        simpa using (Finset.card_le_univ (Finset.univ.filter (fun i : Fin (PhysicalM F t) =>
          ¬ Function.Injective (fun j => (wordFactoryFormula F t (⟨z,Q⟩ : FactoryPhysical F t) i j).1))))
      exact ((Probe.mono _ hcount).trans_eq (Probe.avg_const _ _)).trans (le_add_of_nonneg_left hE)
  rw [Probe.add,Probe.avg_const,Probe.scale,← bad_avg] at hb
  unfold factoryPhysicalLaw physicalBaseLaw
  rw [avg_stacked]
  change Probe.avg T f ≤ _
  refine hb.trans_eq ?_
  unfold E M T
  ring

#print axioms factoryBounded_from_macro
#print axioms factory_tape_repeat_charge
#print axioms factory_actual_repeat_charge
end Response.SATModel.EnergyBridge
