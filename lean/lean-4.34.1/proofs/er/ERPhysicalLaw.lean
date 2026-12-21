module

public import ERPriceLaw
public import ERPriceCalibration
@[expose] public section

/-! The report law on the actual reduced prefix is supported on
calibrated channels and reads out the normalized public bill. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

section
open ReportFixed MeasureTheory
variable {A : Type} [Fintype A] [Nonempty A] {k l : ℕ} (π : Stars l A k)
    {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {rev : A → A} {m H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m (2*B l) H) (p : Probe.Law A)
    {ρ p₀ : ℝ} (near : b.NearStock p ρ)
    (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (T : ℕ) [NeZero T]

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

theorem empirical_balance (a : A) :
    (∫ Γ, bias p a Γ ∂(empirical π b p near hρ h₀ hp₀ T).val) = 0 := by
  unfold empirical stageReportLaw
  rw [atoms_read]
  have clear {X : Type} [Fintype X] (q : Probe.Law X) (f : X → ℝ)
      (zero : ∀ x, f x = 0) : avg q f = 0 := by
    rw [funext zero,avg_const]
  refine clear _ _ (fun o => ?_)
  obtain ⟨C,e⟩ := actual_at b p (tapes π 0) starTags (portLayout l) near hρ h₀ hp₀ o.1 o.2
  erw [e]
  exact abs_eq_zero.mpr (sub_eq_zero.mpr (centeredChannel_calibrated C a))

end

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

open ReportFixed MeasureTheory

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

structure Trial (hd : 0 < d) (π : Stars l A k) (rev : A → A) where
  size : ℕ
  blocks : ℕ
  lower : start (B l) (earlyPairs l size) ≤ blocks
  upper : blocks < N d l size
  row : LateRow hd π rev size blocks

variable {p₀ : ℝ} (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    (z : Trial hd π rev)

def Trial.law :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  empirical π (z.row.shorter (suffix_size z.lower)).trial (marginal hd π)
    (z.row.prefix_near z.lower) (tol_pos z.size) h₀ hp₀ (depths z.size)

theorem Trial.cost :
    (depths z.size:ℝ)⁻¹ * z.row.prefixBill z.lower h₀ hp₀ =
      B l * ∫ Γ, reportScore π rev (tag hd l) (marginal hd π) Γ ∂(z.law h₀ hp₀).val := by
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  exact public_integral π (z.row.shorter (suffix_size z.lower)).trial (marginal hd π)
    (z.row.prefix_near z.lower) (tol_pos z.size) h₀ hp₀ (depths z.size) rfl (tag hd l)

theorem Trial.balance (a : A) :
    (∫ Γ, bias (marginal hd π) a Γ ∂(z.law h₀ hp₀).val) = 0 := by
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  exact empirical_balance π (z.row.shorter (suffix_size z.lower)).trial (marginal hd π)
    (z.row.prefix_near z.lower) (tol_pos z.size) h₀ hp₀ (depths z.size) a

#print axioms Trial.cost
#print axioms Trial.balance
end Response.ERLower.Macro
