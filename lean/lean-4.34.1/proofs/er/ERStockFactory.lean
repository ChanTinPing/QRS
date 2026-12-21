module

public import ERStockPath
public import ERWarningExterior
public import ERMarkedSteps
@[expose] public section

/-! The only entropy input is the marked comparison for the actual
compressed sampler. All laws and histories may depend on the cutoff. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe WordKernel
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} [NeZero k] {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (ρ : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

theorem repair_of_stock (hr : ∀ l, Function.Involutive (ρ l))
    (out : ∀ l, C l → Option (Fin k))
    (rules : ∀ᶠ l in atTop, starRules (ρ l) (out l) (P l))
    (sy : ∀ᶠ l in atTop, ∀ b, supply hd (P l) (ρ l b) = supply hd (P l) b)
    (paths : PathDecay hd ρ P)
    (paid : MarkedSteps hd (fun l => Stock.reverse hd (P l) (ρ l))
      (fun l => Stock.compress hd (P l))) : RawRepair k d := by
  let R := fun l => Stock.reverse hd (P l) (ρ l)
  let S := fun l => Stock.compress hd (P l)
  have inv (l) : Function.Involutive (R l) := Stock.involutive hd (P l) (ρ l) (hr l)
  have eq : ∀ᶠ l in atTop, ∀ b, supply hd (S l) (R l b) = supply hd (S l) b :=
    sy.mono fun l => Stock.symmetric hd (P l) (ρ l)
  refine repair_of_stars hd R S inv (fun l a => out l a.val) ?_ eq
    (Stock.paths hd ρ P sy paths) (late_of_steps hd R S inv eq
      (Eventually.of_forall fun l => Stock.positive hd (P l)) (steps_of_marked hd R S paid))
  filter_upwards [sy,rules] with l sym ok
  exact Stock.rules hd (P l) (ρ l) sym (out l) ok

variable {J : ℕ → Type} [∀ l, Fintype (J l)]
    (hk : 2 ≤ k) (ν : ∀ l, Probe.Law (J l)) (U : ∀ l, J l → ER.Law)
    (build : ∀ l, Builder (J l) l)

def wordStars (l : ℕ) := stars hk (ν l) (U l) (build l)

def wordStock (l : ℕ) := Stock.compress hd (wordStars hk ν U build l)

def wordRev (l : ℕ) := Stock.reverse hd (wordStars hk ν U build l) Prod.swap

omit [∀ l, Fintype (C l)] in
theorem repair_of_words (win : SoftWindow ((k:ℝ)-1) d)
    (balanced : ∀ᶠ l in atTop, Stationary hk (ν l) (U l) hd (build l))
    (small : ∀ᶠ l in atTop, ∃ Q : ER.Law, Mixture (ν l) (U l) Q ∧ wild Q ≤ 1/((k:ℝ)-1))
    (paid : MarkedSteps hd (wordRev hd hk ν U build) (wordStock hd hk ν U build)) :
    RawRepair k d := by
  let S := wordStars hk ν U build
  let R := fun l => (Prod.swap : Tag (J l) k → Tag (J l) k)
  have rule : ∀ᶠ l in atTop, starRules (R l) send (S l) :=
    Eventually.of_forall fun l => WordKernel.valid hk (ν l) (U l) (build l)
  have eq : ∀ᶠ l in atTop, ∀ b, supply hd (S l) (R l b) = supply hd (S l) b :=
    balanced.mono fun l => WordKernel.symmetric hk (ν l) (U l) hd (build l)
  refine repair_of_stock hd R S (fun _ _ => rfl) (fun _ => send) rule eq
    (paths_of_history hd win R S (fun _ => send) (fun _ => side) rule eq ?_) paid
  filter_upwards [balanced,small] with l stat low
  obtain ⟨Q,mix,tiny⟩ := low
  exact ⟨_,_,_,Q,tiny,history hk (ν l) (U l) hd (build l) mix stat⟩

#print axioms repair_of_words
end Response.ERLower.Macro
