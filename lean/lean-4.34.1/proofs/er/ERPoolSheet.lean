module

public import ERPortResidual
@[expose] public section

/-! Conditional on the public partition and the private star data,
only the displayed order is random. The independent score below
depends on the star data alone. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical

structure Sheet (A : Type) (m k : ℕ) where
  g : Slots m → Option (Fin k)
  out : Slots m → Option (Fin k)
  tag : Slots m → A
  law : Probe.Law (Shuffle m)

namespace Sheet
variable {A : Type} {m k : ℕ}

def run (s : Sheet A m k) := push s.law (display s.g s.out)

def orderly (rev : A → A) (h : ℕ) (s : Sheet A m k) :=
  Symmetric s.law s.tag ∧ Matched s.law s.tag rev h ∧
  ∀ e, s.law.w e ≠ 0 → glued h (display s.g s.out e)

end Sheet
end Response.ERLower.PortPool

namespace Response.ERLower.Macro
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph PortPool
open scoped Classical

variable {d : ℝ} {K : ℕ → ℕ} {i k : ℕ} {A : Type}
    (z : Draw d K i) (s : Sheet A (M d (K i) i) k)

theorem star_degree (x : Slots (M d (K i) i)) : (others (starNames z) x).card ≤ K i := by
  let t : MarkedSample (M d (K i) i) 1 := (1,fun _ => none,fun _ => none)
  obtain ⟨j,a,b,rfl⟩ := all_ports z t x
  have sub : others (starNames z) (port z t j a b) ⊆
      (univ.erase b).image (port z t j a) := by
    intro y hy
    obtain ⟨_,eq,ne⟩ := mem_filter.mp hy
    have same : (starNames z ∘ t.1) y = (j,name (z j) a) := eq.trans (port_name z t j a b)
    obtain ⟨c,rfl⟩ := (same_star _ _ _ _ _).mp same
    exact mem_image.mpr ⟨c,mem_erase.mpr ⟨mt (congrArg _) ne,mem_univ _⟩,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  exact Nat.le_of_lt_succ (z j).isLt

theorem starOK_display (e : Shuffle (M d (K i) i))
    (ok : starOK z (display s.g s.out 1)) : starOK z (display s.g s.out e) := by
  intro j a
  have one : (1 : Shuffle (M d (K i) i)).symm = 1 := rfl
  simpa only [one,display,Function.comp_def,port,apply_symm_apply,Perm.one_apply] using ok j a

def ready (rev : A → A) (h : ℕ) :=
  starOK z (display s.g s.out 1) ∧ s.orderly rev h

def sheetTest (rev : A → A) (h r : ℕ) : ℝ :=
  if ready z s rev h then min 1 (independent (starNames z) s.g s.tag rev r) else 1

theorem risk_le_one (h r : ℕ) (t : MarkedSample (M d (K i) i) k) : risk h r z t ≤ 1 := by
  rw [risk]
  split
  · have bound : aliveCount h r (starNames z) t ≤ M d (K i) i :=
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    by_cases h0 : M d (K i) i = 0
    · simp [rootRate,h0]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)).mpr (Nat.cast_le.mpr bound)
  exact le_rfl

theorem growth_nn (D r : ℕ) : 0 ≤ growth D r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [growth]; positivity

theorem sheet_bound [Fintype A] {rev : A → A} (hr : Function.Involutive rev) (h r : ℕ) :
    avg s.run (risk h r z) ≤ sheetTest z s rev h r +
      overhead (Fintype.card A) (K i) r (M d (K i) i) h := by
  have nn : 0 ≤ overhead (Fintype.card A) (K i) r (M d (K i) i) h :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (bill_nn _ _ _))
      (growth_nn _ _)) (Nat.cast_nonneg _)
  have one : avg s.run (risk h r z) ≤ 1 :=
    (Probe.mono s.run (g:=fun _ => 1) (risk_le_one z h r)).trans_eq (avg_const _ _)
  rw [sheetTest]
  split
  next ok =>
    rw [← min_add_add_right]
    refine le_min (one.trans (le_add_of_nonneg_right nn)) ?_
    obtain ⟨valid,sy,ma,gl⟩ := ok
    rw [Sheet.run,avg_push]
    refine le_trans ?_ (avg_rate (starNames z) s.g s.out s.law s.tag rev h r hr
      (star_degree z) sy ma)
    apply sum_le_sum
    intro e _
    by_cases he : s.law.w e = 0
    · simp [he]
    simp only [risk,ite_eq_left (And.intro (starOK_display z s e valid) (gl e he)),rootRate]
    exact le_rfl
  exact one.trans (le_add_of_nonneg_right nn)

#print axioms sheet_bound
end Response.ERLower.Macro
