module

public import ERPhysicalLaw
public import ERPriceWeak
public import ERBilling
@[expose] public section

/-! A uniform fixed-report price bound and the physical multiplier
residual suffice for the whole late-window bill. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

open ReportFixed MeasureTheory

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

open scoped BoundedContinuousFunction

def Trial.late (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  comap (Trial.size (hd:=hd) (π:=π) (rev:=rev)) atTop

def ResidualAt (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∃ p₀ : ℝ, ∃ h₀ : 0 < p₀, ∃ hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a,
    vanishing hd π rev (Trial.late hd π rev) (fun z => z.law h₀ hp₀)

def FixedPrice (hd : 0 < d) (π : Stars l A k) (rev : A → A) (δ : ℝ) :=
  ∃ fallback : Posterior A, ∀ Γ, Calibrated Γ (marginal hd π) →
    macroUpdate hd π rev fallback Γ = Γ.val →
      reportScore π rev (tag hd l) (marginal hd π) Γ ≤ δ

variable {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

theorem bill_of_fixed (res : ∀ᶠ l in atTop, ResidualAt hd (P l) (rev l))
    (score : ∀ ε > 0, ∀ᶠ l in atTop, FixedPrice hd (P l) (rev l) ε) :
    Billing hd rev P := by
  intro ε he
  filter_upwards [res,score (ε/2) (half_pos he)] with l residual fix
  obtain ⟨p₀,h₀,hp₀,vanish⟩ := residual
  obtain ⟨fallback,sign⟩ := fix
  have cmp := eventual_score hd (P l) (rev l) fallback _
    (score_continuous (P l) (rev l) (tag hd l) (marginal hd (P l))) (half_lt_self he)
    sign _ (fun z a => Trial.balance h₀ hp₀ z a) vanish
  refine ⟨p₀,h₀,hp₀,?_⟩
  obtain ⟨s,hs,sub⟩ := cmp
  filter_upwards [hs] with i hi
  intro n lo top b
  let z : Trial hd (P l) (rev l) := ⟨i,n,lo,top,b⟩
  have bound : (∫ Γ, reportScore (P l) (rev l) (tag hd l) (marginal hd (P l)) Γ
      ∂(z.law h₀ hp₀).val) ≤ ε := sub (show z.size ∈ s from hi)
  have cost := (z.cost h₀ hp₀).trans_le
    (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (B l)))
  rw [mul_comm (B l:ℝ)] at cost
  exact (inv_mul_le_iff₀ (show 0 < (depths z.size:ℝ) by exact_mod_cast
    (depth_bounds l z.size).1)).mp cost

#print axioms bill_of_fixed
end Response.ERLower.Macro
