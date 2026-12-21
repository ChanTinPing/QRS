module

public import ERResidualReturn
@[expose] public section

/-! The remaining finite comparison only needs the actual physically
supported typed branches. A comparison on a zero branch is unnecessary. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable [Nonempty A] {l k n m h : ℕ} {d r : ℝ} {hd : 0 < d} {π : Stars l A k} {rev : A → A}
  [Nonempty (Slots (n*B l))] [NeZero (2*h)]
  (b : Buffer hd π rev n m h r) (T : ℕ) [NeZero T] (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def branchGap (s : Slots (n*B l)) (t : FactoryPort l) :=
  let q := trulyRootedNomination b.trial socketAt s t
  physicalRead b.trial T q (namedRead b.trial T a g s) -
    physicalRead b.trial T q (fun o v => socketPrice hd π rev a g t (graphChannel b.trial o v))

theorem average_branch :
    oldRead b.trial (tapes π 0) starTags (portLayout l) T a g - returnRead b T a g =
      avg (actualNominationLaw b.trial socketAt) (fun x => branchGap b T a g x.1 x.2) := by
  rw [old_nomination b.trial (tapes π 0) starTags (portLayout l) T socketAt]
  unfold returnRead nominated
  rw [← Reverse.avg_sub]
  rfl

private theorem support_avg {X : Type} [Fintype X] (μ : Probe.Law X) (f : X → ℝ)
    {ε : ℝ} (h : ∀ x, 0 < μ.w x → |f x| ≤ ε) : |avg μ f| ≤ ε := by
  refine (abs_avg μ f).trans ?_
  rw [← avg_const μ ε]
  apply sum_le_sum
  intro x _
  obtain e|p := (μ.nonneg x).eq_or_lt
  · rw [← e,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x p) p.le

theorem branches_suffice {ε : ℝ}
    (h : ∀ s t, 0 < (actualNominationLaw b.trial socketAt).w (s,t) →
      |branchGap b T a g s t| ≤ ε) :
    |oldRead b.trial (tapes π 0) starTags (portLayout l) T a g - returnRead b T a g| ≤ ε := by
  rw [average_branch]
  exact support_avg _ _ (fun x => h x.1 x.2)

#print axioms branches_suffice
end Response.ERLower.Macro
