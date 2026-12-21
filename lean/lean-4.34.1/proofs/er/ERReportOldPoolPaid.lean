module

public import ERReportPaidPair
public import Response.ERLower.OfferCap
@[expose] public section

/-! The paid-report drift does not need a real even repair block.
The window package can use the empty block to carry the old physical
pool and truthful pins; the independently supplied offer K remains
the actual star's distribution, including odd excess degree. -/
open scoped Classical BigOperators
open Finset Real MeasureTheory Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S I W U : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype W] [Fintype U]
    [Nonempty A] [Nonempty S] [Nonempty I] {rev : A → A} {t L : ℕ}
    (base : Probe.Law W) (words : W → S → A) (pool : (x : W) → Pairing rev (words x))
    (G : Graph S) (common : ∀ x, (pool x).adj = G)
    (holes : I ≃ {x : S // ∀ y, ¬ G x y})

def oldPoolFrame : SingleWindowData rev I S Empty W Unit Unit 0 :=
  bufferedWindow base words pool G common holes (atom ()) (fun _ => Fin.elim0)
    (atom ()) (fun _ => Empty.elim) (Fintype.equivOfCardEq (by simp)) (fun _ _ => Nat.zero_le _)

omit [Fintype A] [Fintype I] [Nonempty A] [Nonempty S] [Nonempty I] in
theorem old_pool_frame_literal :
    (oldPoolFrame base words pool G common holes).base = base ∧
    (oldPoolFrame base words pool G common holes).words = words ∧
    (oldPoolFrame base words pool G common holes).pool = pool ∧
    (oldPoolFrame base words pool G common holes).window.query = Tables.colour words :=
  ⟨rfl,rfl,rfl,rfl⟩

variable (p : Probe.Law A) {ρ p₀ : ℝ}
    (near : (oldPoolFrame base words pool G common holes).RelativeStock p ρ)
    (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (freshLaw : Probe.Law U) (fresh : U → Fin t → A)
    (hL : 0 < L) (room : ∀ x a, L+t ≤ (pool x).stock a)

private theorem positive_offer_prior (y : Fin t → I) : 0 < (Probe.uniform (Fin t → I)).w y := by
  unfold Probe.uniform
  positivity

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

def paidActualOldPool (T : ℕ) [NeZero T] : ProbabilityMeasure (Channel A × Channel A) :=
  let M := oldPoolFrame base words pool G common holes
  let K := actualOffer (rev := rev) (onePoolTable (A:=A) (holes.toEmbedding.trans
    (Function.Embedding.subtype _))) words freshLaw fresh
  let C := ((Fintype.card I:ℝ)/L)^t
  actualPaidPair M p near hρ h₀ hp₀ K (Probe.uniform (Fin t → I))
    (C := C) (by unfold C; exact pow_pos (div_pos (by positivity) (by exact_mod_cast hL)) _) positive_offer_prior
    (actual_offer_cap (onePoolTable (A:=A) (holes.toEmbedding.trans
      (Function.Embedding.subtype _))) words pool (fun x => onePoolTable_exact holes (pool x) (common x))
      freshLaw fresh hL room) T

/-- The whole pre/post measured report drift for the genuine offer of
a real fresh star of arbitrary residual degree t; the null auxiliary
frame is just the old graph and the unchanged true pins. -/
theorem paid_actual_pool_moment (j : A →₀ ℕ) (T : ℕ) [NeZero T] :
    ∫ x, |momentRead j x.1 - momentRead j x.2|
      ∂(paidActualOldPool base words pool G common holes p near hρ h₀ hp₀ freshLaw fresh hL room T).val ≤
        testSize j * (Fintype.card A * (((Fintype.card I:ℝ)/L)^t * Real.sqrt (Real.sqrt
          (((Fintype.card (S × A) : ℝ) / Fintype.card I) / T))) +
          Fintype.card A * (2 * (ρ / (ρ + p₀)))) := by
  apply actualPaidPair_moment_drift

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.paid_actual_pool_moment
