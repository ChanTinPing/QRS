module

public import SATEnergyMicroClock
@[expose] public section

/-!
# Physical three-branch soft tie bill

At fixed branch fields, before the testing clause is imposed, each branch has
an independent status: hard false, hard true, or soft with an adoption clock.
Delete exactly the all-hard-false tuple, normalize at the displayed fields,
and average over those fields independently. Thus this is a genuine finite
law, not an independence assertion made after the clause is observed. The
identification of the marked-tree law with this finite observation and the
construction of the bounded marginal clock masses are separate steps.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Response.ER Finset

variable {T : Type} [Fintype T]

abbrev ClockStatus (T : Type) := Sum Bool (Option T)
abbrev BranchClock (T : Type) [Fintype T] := Probe.Law (ClockStatus T)

def branchFault (q : BranchClock T) : ℝ := q.w (.inl false)

def branchSoft (q : BranchClock T) : ℝ := ∑ t : Option T, q.w (.inr t)

def clauseZ (a b c : BranchClock T) : ℝ :=
  1 - branchFault a * branchFault b * branchFault c

def branchProd (a b c : BranchClock T) (f : ClockStatus T → ClockStatus T → ClockStatus T → ℝ) :
    ℝ := Probe.avg a fun i => Probe.avg b fun j => Probe.avg c fun k => f i j k

private theorem branchFault_le_one (q : BranchClock T) : branchFault q ≤ 1 := by
  rw [← q.total]
  exact Finset.single_le_sum (f := q.w) (fun i _ => q.nonneg i) (Finset.mem_univ _)

theorem branchSoft_le (q : BranchClock T) : branchSoft q ≤ 1 - branchFault q := by
  have e := q.total
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at e
  have hn := q.nonneg (.inl true)
  unfold branchSoft branchFault
  linarith

theorem one_sub_fault_le_z (a b c : BranchClock T) :
    1 - branchFault a ≤ clauseZ a b c := by
  unfold clauseZ
  have ha : 0 ≤ branchFault a := a.nonneg _
  have hb : 0 ≤ branchFault b := b.nonneg _
  have hc : 0 ≤ branchFault c := c.nonneg _
  have hbc : branchFault b * branchFault c ≤ 1 :=
    (mul_le_of_le_one_right hb (branchFault_le_one c)).trans (branchFault_le_one b)
  have hh := mul_le_of_le_one_right ha hbc
  rw [← mul_assoc] at hh
  linarith

theorem not_all_hard_false_mass (a b c : BranchClock T) :
    branchProd a b c (fun i j k => if i ≠ .inl false ∨ j ≠ .inl false ∨ k ≠ .inl false
      then 1 else 0) = clauseZ a b c := by
  have hs (i j k : ClockStatus T) :
      (if i ≠ .inl false ∨ j ≠ .inl false ∨ k ≠ .inl false then 1 else 0 : ℝ) =
      1 - (if i = .inl false then 1 else 0)
        * (if j = .inl false then 1 else 0) * (if k = .inl false then 1 else 0) := by
    by_cases hi : i = .inl false <;> by_cases hj : j = .inl false <;>
      by_cases hk : k = .inl false <;> simp [hi,hj,hk]
  have hb (q : BranchClock T) : Probe.avg q
      (fun i => (if i = .inl false then 1 else 0 : ℝ)) = branchFault q := by
    classical
    simp [Probe.avg, mul_ite, branchFault]
  have avgSub {X : Type} [Fintype X] (μ : Probe.Law X) (f g : X → ℝ) :
      Probe.avg μ (fun x => f x - g x) = Probe.avg μ f - Probe.avg μ g := by
    simp only [Probe.avg, mul_sub, Finset.sum_sub_distrib]
  have avgRight {X : Type} [Fintype X] (μ : Probe.Law X) (f : X → ℝ) (r : ℝ) :
      Probe.avg μ (fun x => f x * r) = Probe.avg μ f * r := by
    simp_rw [mul_comm _ r, Probe.scale]
  simp_rw [branchProd,hs,avgSub,Probe.avg_const,Probe.scale,hb,avgRight]
  have hp : (Probe.avg a fun i => Probe.avg b fun j =>
      (if i = .inl false then 1 else 0 : ℝ) * (if j = .inl false then 1 else 0)) =
        branchFault a * branchFault b := by
    simp_rw [Probe.scale, hb, avgRight,hb]
  rw [hp,clauseZ]

/-- The event in which the first two ports are soft with equal prescribed
clocks automatically survives the condition. The third branch integrates
out even though the normalizer still depends on its field. -/
theorem conditioned_clock_mass (a b c : BranchClock T) (t : Option T) :
    branchProd a b c (fun i j k =>
      (if (i = .inr t ∧ j = .inr t) ∧
        (i ≠ .inl false ∨ j ≠ .inl false ∨ k ≠ .inl false) then 1 else 0) /
          clauseZ a b c) =
    a.w (.inr t) * b.w (.inr t) / clauseZ a b c := by
  have hs (i j k : ClockStatus T) :
      (if (i = .inr t ∧ j = .inr t) ∧
        (i ≠ .inl false ∨ j ≠ .inl false ∨ k ≠ .inl false) then 1 else 0 : ℝ) =
      if i = .inr t ∧ j = .inr t then 1 else 0 := by
    by_cases hh : i = .inr t ∧ j = .inr t
    · simp [hh]
    · simp [hh]
  simp only [branchProd,hs,Probe.avg_const]
  simp only [Probe.avg, ite_div, zero_div, mul_ite]
  simp [ite_and,div_eq_mul_inv,mul_assoc]


def fieldTie {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (u : Probe.Law U) (v : Probe.Law V) (w : Probe.Law W)
    (a : U → BranchClock T) (b : V → BranchClock T) (c : W → BranchClock T)
    (t : Option T) : ℝ :=
  Probe.avg u fun i => Probe.avg v fun j => Probe.avg w fun k =>
    (a i).w (.inr t) * (b j).w (.inr t) / clauseZ (a i) (b j) (c k)

/-- The denominator can be discarded without independence after selection:
only the *bare* field laws factor into the three averages. -/
theorem fieldTie_le {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (u : Probe.Law U) (v : Probe.Law V) (w : Probe.Law W)
    (a : U → BranchClock T) (b : V → BranchClock T) (c : W → BranchClock T)
    (ha : ∀ i, branchFault (a i) < 1) (t : Option T) :
    fieldTie u v w a b c t ≤
      (Probe.avg u (fun i => (a i).w (.inr t) / (1 - branchFault (a i)))) *
      Probe.avg v (fun j => (b j).w (.inr t)) := by
  unfold fieldTie
  calc
    _ ≤ Probe.avg u (fun i => Probe.avg v (fun j => Probe.avg w (fun _ =>
      ((a i).w (.inr t) / (1 - branchFault (a i))) * (b j).w (.inr t)))) := by
        apply Probe.mono u
        intro i
        apply Probe.mono v
        intro j
        apply Probe.mono w
        intro k
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left
          (mul_nonneg ((a i).nonneg _) ((b j).nonneg _))
          (sub_pos.mpr (ha i)) (one_sub_fault_le_z _ _ _)
    _ = _ := by
        simp only [Probe.avg_const, Probe.scale]
        have hr : (fun i => ((a i).w (.inr t) / (1 - branchFault (a i))) *
            Probe.avg v (fun j => (b j).w (.inr t))) =
          (fun i => Probe.avg v (fun j => (b j).w (.inr t)) *
            ((a i).w (.inr t) / (1 - branchFault (a i)))) := funext (fun _ => mul_comm _ _)
        rw [hr, Probe.scale, mul_comm]

/-- North's microbatch pair bound: the costs charged are the actual
simultaneous clocks under the same testing-clause law. -/
theorem sum_fieldTie_le {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (u : Probe.Law U) (v : Probe.Law V) (w : Probe.Law W)
    (a : U → BranchClock T) (b : V → BranchClock T) (c : W → BranchClock T)
    (ha : ∀ i, branchFault (a i) < 1) {ε tail : ℝ}
    (he : 0 ≤ ε) (ht : 0 ≤ tail)
    (hfinite : ∀ t : T, Probe.avg v (fun j => (b j).w (.inr (some t))) ≤ ε)
    (hinfty : ∀ i, (a i).w (.inr none) ≤ tail * branchSoft (a i)) :
    (∑ t : Option T, fieldTie u v w a b c t) ≤ ε + tail := by
  let A (t : Option T) := Probe.avg u (fun i => (a i).w (.inr t) / (1 - branchFault (a i)))
  let B (t : Option T) := Probe.avg v (fun j => (b j).w (.inr t))
  have Anon (t : Option T) : 0 ≤ A t :=
    Probe.nonneg _ fun i => div_nonneg ((a i).nonneg _) (sub_pos.mpr (ha i)).le
  have hA : ∑ t : T, A (some t) ≤ 1 := by
    unfold A
    rw [← Probe.avg_sum]
    refine (Probe.mono u (g := fun _ => 1) ?_).trans_eq (Probe.avg_const u 1)
    intro i
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (sub_pos.mpr (ha i))).mpr
    rw [one_mul]
    have hs := branchSoft_le (a i)
    rw [branchSoft,Fintype.sum_option] at hs
    have hn := (a i).nonneg (.inr none)
    linarith
  have hnone : A none ≤ tail := by
    refine (Probe.mono u (g := fun _ => tail) ?_).trans_eq (Probe.avg_const u tail)
    intro i
    apply (div_le_iff₀ (sub_pos.mpr (ha i))).mpr
    exact (hinfty i).trans (mul_le_mul_of_nonneg_left (branchSoft_le (a i)) ht)
  have hB : B none ≤ 1 := by
    refine (Probe.mono v (g := fun _ => 1) ?_).trans_eq (Probe.avg_const v 1)
    intro j
    rw [← (b j).total]
    exact Finset.single_le_sum (f := (b j).w) (fun k _ => (b j).nonneg k) (Finset.mem_univ _)
  rw [Fintype.sum_option]
  calc
    _ ≤ A none * B none + ∑ t : T, A (some t) * B (some t) :=
      add_le_add (fieldTie_le u v w a b c ha none)
        (Finset.sum_le_sum fun t _ => fieldTie_le u v w a b c ha (some t))
    _ ≤ tail + ε := by
      apply add_le_add ((mul_le_of_le_one_right (Anon _) hB).trans hnone)
      calc
        _ ≤ ∑ t : T, ε * A (some t) := Finset.sum_le_sum fun t _ => by
          rw [mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hfinite t) (Anon _)
        _ ≤ ε := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right he hA
    _ = _ := add_comm _ _


private theorem branchProd_atoms (a b c : BranchClock T)
    (f : ClockStatus T → ClockStatus T → ClockStatus T → ℝ) :
    branchProd a b c f = ∑ i : ClockStatus T, ∑ j : ClockStatus T, ∑ k : ClockStatus T,
      (a.w i * b.w j * c.w k) * f i j k := by
  unfold branchProd Probe.avg
  simp_rw [Finset.mul_sum, mul_assoc]

/-- Actual normalized finite law on the three statuses once the displayed
fields are fixed. The only deleted atom is the incompatible triple. -/
def legalClockLaw (a b c : BranchClock T) (hz : 0 < clauseZ a b c) :
    Probe.Law (ClockStatus T × ClockStatus T × ClockStatus T) where
  w ijk := (if ijk.1 ≠ .inl false ∨ ijk.2.1 ≠ .inl false ∨ ijk.2.2 ≠ .inl false
    then a.w ijk.1 * b.w ijk.2.1 * c.w ijk.2.2 else 0) / clauseZ a b c
  nonneg ijk := div_nonneg (by
    split_ifs
    · exact mul_nonneg (mul_nonneg (a.nonneg _) (b.nonneg _)) (c.nonneg _)
    · rfl) hz.le
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_div]
    rw [div_eq_iff hz.ne', one_mul]
    rw [← not_all_hard_false_mass, branchProd_atoms]
    simp only [mul_ite, mul_one, mul_zero]

/-- Exact joint tie mass in the normalized law. -/
theorem legalClockLaw_both (a b c : BranchClock T) (hz : 0 < clauseZ a b c)
    (t : Option T) :
    Probe.avg (legalClockLaw a b c hz) (fun z =>
      if z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0) =
    a.w (.inr t) * b.w (.inr t) / clauseZ a b c := by
  rw [← conditioned_clock_mass a b c t, branchProd_atoms]
  simp only [Probe.avg,legalClockLaw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i = .inr t ∧ j = .inr t
  · simp [h,div_eq_mul_inv]
  · simp [h]


/-- Observe three independent bare fields, then take the selected law
conditioned at the observed fields, not a single annealed tilt. -/
def fieldClockLaw {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (u : Probe.Law U) (v : Probe.Law V) (w : Probe.Law W)
    (a : U → BranchClock T) (b : V → BranchClock T) (c : W → BranchClock T)
    (ha : ∀ i, branchFault (a i) < 1) :
    Probe.Law (ClockStatus T × ClockStatus T × ClockStatus T) :=
  Response.SATGraph.mix u fun i => Response.SATGraph.mix v fun j =>
    Response.SATGraph.mix w fun k => legalClockLaw (a i) (b j) (c k)
      ((sub_pos.mpr (ha i)).trans_le (one_sub_fault_le_z _ _ _))

theorem fieldClockLaw_ties {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (u : Probe.Law U) (v : Probe.Law V) (w : Probe.Law W)
    (a : U → BranchClock T) (b : V → BranchClock T) (c : W → BranchClock T)
    (ha : ∀ i, branchFault (a i) < 1) {ε tail : ℝ}
    (he : 0 ≤ ε) (ht : 0 ≤ tail)
    (hfinite : ∀ t : T, Probe.avg v (fun j => (b j).w (.inr (some t))) ≤ ε)
    (hinfty : ∀ i, (a i).w (.inr none) ≤ tail * branchSoft (a i)) :
    Probe.avg (fieldClockLaw u v w a b c ha) (fun z =>
      if ∃ t : Option T, z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0) ≤ ε + tail := by
  have hs (z : ClockStatus T × ClockStatus T × ClockStatus T) :
      (if ∃ t : Option T, z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0 : ℝ) =
      ∑ t : Option T, if z.1 = .inr t ∧ z.2.1 = .inr t then 1 else 0 := by
    by_cases hh : ∃ t : Option T, z.1 = .inr t ∧ z.2.1 = .inr t
    · obtain ⟨t,ht₁,ht₂⟩ := hh
      simp [ht₁,ht₂]
    · simp only [hh,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro t _
      have hn : ¬ (z.1 = .inr t ∧ z.2.1 = .inr t) := fun ht' => hh ⟨t,ht'⟩
      simp [hn]
  simp_rw [hs,Probe.avg_sum,fieldClockLaw,Response.SATGraph.avg_mix,legalClockLaw_both]
  exact sum_fieldTie_le u v w a b c ha he ht hfinite hinfty

#print axioms fieldClockLaw_ties

#print axioms legalClockLaw
#print axioms legalClockLaw_both

#print axioms one_sub_fault_le_z
#print axioms not_all_hard_false_mass
#print axioms conditioned_clock_mass
#print axioms fieldTie_le
#print axioms sum_fieldTie_le

end Response.SATModel.EnergyBridge
