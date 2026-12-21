module

public import Response.SAT.GPivot
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection
open Barrier.Trial
variable {ρ : Law} {A : ChannelLaw} {w : Domain → ℝ} {c : ℝ}

theorem expand (hr : Regular ρ) (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w)
    (hb : Budget ρ A c w) (i j : Domain) :
    L ρ A c w i j = ∑ o : Bool, ∫ s, entry ρ c w i j (o,s) ∂coupled A A := by
  have hh : Integrable (fun z => ∫ Y, kernel c w i j z Y ∂ρ.toMeasure) (pool A ρ) :=
    ((transport h hc g hb).lift (core_bound hr g) j (point i)).1.congr
      (pool_collapse h g ρ c i j).symm
  have hi : Integrable (entry ρ c w i j) (env A) := hh.integral_prod_left
  rw [L,pool,integral_prod _ hh]
  change (∫ b, entry ρ c w i j b ∂env A) = _
  rw [env,integral_prod _ hi,integral_count]

theorem symmetry (hr : Regular ρ) (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w)
    (hb : Budget ρ A c w) (i j : Domain) :
    L ρ A c w i j = L ρ A c w j i := by
  rw [expand hr h hc g hb,expand hr h hc g hb]
  apply Finset.sum_congr rfl
  intro o _
  have hs : ∀ᵐ s ∂coupled A A, Live s :=
    (Measure.quasiMeasurePreserving_fst.ae h.1).and
      (Measure.quasiMeasurePreserving_snd.ae h.1)
  apply (integral_congr_ae (hs.mono fun s hl =>
    pivot (b := (o,s)) hl ρ c w i j)).trans
  cases o
  · rfl
  exact integral_prod_swap (μ := A.toMeasure) (ν := A.toMeasure)
    (fun s => entry ρ c w j i (true,s))

theorem moving (hr : Regular ρ) (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w)
    (hb : Budget ρ A c w) (x : Barrier.Trial Domain) :
    form (L ρ A c w) x x ≤ form (K ρ w) x x :=
  finite_bound hr g (symmetry hr h hc g hb) (transport h hc g hb) x

end Response.SAT.Frame
#print axioms Response.SAT.Frame.moving