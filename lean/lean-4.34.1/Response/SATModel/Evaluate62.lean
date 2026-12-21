module

public import Response.SATModel.Funded
@[expose] public section

/-!
# Exact readout of the two probe columns

The three evaluations are Horner recurrences on signed integers,
independently of how the columns were proposed. The only remaining
arm-specific tests in Fit are the two column approximation bounds.
-/
namespace Response.SATModel.Field.Poles
open Finset
open ER (Law)

def tally (D : ℕ → ℤ) (p : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => 100 * tally D p k + D k * p^(k+1)

theorem tallies :
    tally sx 31 62 ≤ (diagL-192000000000)*100^63 ∧
    |tally sy 31 62 - cross*100^63| ≤ 8000000000 * 100^63 ∧
    tally sy 78 62 ≤ (diagR-192000000000)*100^63 := by decide +kernel

theorem tally_eval (D : ℕ → ℤ) (p : ℤ) (x : Probe) (hp : 1 - x.val.val = (p:ℝ)/100) :
    assign (atom x) (fun i => (D i:ℝ)/10^17) =
      (tally D p 62:ℝ)/(10^17 * 100^62) := by
  unfold assign
  suffices ∀ k : ℕ, ∑ i ∈ range k,coord (atom x) i * ((D i:ℝ)/10^17) =
      (tally D p k:ℝ)/(10^17 * 100^k) from this _
  intro k
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [sum_range_succ,ih,tally,coord_atom,hp,div_pow]
    push_cast
    field_simp
    ring

theorem probe_ll : assign (atom p31) actual.D ≤ actual.a - 0.000192 := by
  change assign (atom p31) (fun i => (sx i:ℝ)/10^17) ≤ (diagL:ℝ)/10^15 - 0.000192
  rw [tally_eval sx 31 p31 (by norm_num [p31,point])]
  have h : (tally sx 31 62:ℝ) ≤ ((diagL:ℝ)-192000000000)*100^63 := by exact_mod_cast tallies.1
  linarith only [h]

theorem probe_lr : |assign (atom p31) actual.E - actual.b| ≤ 0.000008 := by
  change |assign (atom p31) (fun i => (sy i:ℝ)/10^17) - (cross:ℝ)/10^15| ≤ 0.000008
  rw [tally_eval sy 31 p31 (by norm_num [p31,point])]
  have h : |(tally sy 31 62:ℝ) - (cross:ℝ)*100^63| ≤ 8000000000 * 100^63 :=
    by exact_mod_cast tallies.2.1
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h]

theorem probe_rr : assign (atom p78) actual.E ≤ actual.c - 0.000192 := by
  change assign (atom p78) (fun i => (sy i:ℝ)/10^17) ≤ (diagR:ℝ)/10^15 - 0.000192
  rw [tally_eval sy 78 p78 (by norm_num [p78,point])]
  have h : (tally sy 78 62:ℝ) ≤ ((diagR:ℝ)-192000000000)*100^63 := by exact_mod_cast tallies.2.2
  linarith only [h]

theorem fit {R : Law} (hl : ColumnPrice R p31 actual.D) (hr : ColumnPrice R p78 actual.E) :
    actual.Fit R := ⟨hl,hr,probe_ll,probe_lr,probe_rr,det_pos,funded⟩

#print axioms fit
end Response.SATModel.Field.Poles
