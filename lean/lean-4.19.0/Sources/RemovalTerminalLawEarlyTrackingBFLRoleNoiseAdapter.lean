module

public import RemovalTerminalLawEarlyTrackingBFLRoleFamilyHit
public import BookPrivateCavityBFLForwardNoiseFinal
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators
open Filter

def bflSignedLadderLeft (w : List LadderLetter) (σ : Bool) : List LadderLetter :=
  if σ then w else w.dropLast

def bflSignedLadderRight (w : List LadderLetter) (σ : Bool) : List LadderLetter :=
  if σ then w.dropLast else w

theorem bflWordState_no_root_edge (w : List LadderLetter) :
    ∀ e∈(bflWordState w).edges,1<e.2 := by
  unfold bflWordState
  cases H : ladderRun emptyLadder w with
  | none => simp [emptyLadder]
  | some t => exact bflNoise_no_root_edge t w H

theorem bflPhysicalStripScore_noise_eq (N M : ℕ) (γ m₀ : ℝ)
    (w : List LadderLetter) (a b : Fin N) (σ : Bool) (z : TrackingState)
    (hp : 0<bflNoiseDensity m₀ z.index) :
    let l := bflSignedLadderLeft w σ; let r := bflSignedLadderRight w σ
    let ω := bflSignedWeight M w.length (escapeCount w)
    bflNoiseScore (bflWordState l) (bflWordState r)
      (bflWordState_good l) (bflWordState_good r) a b M γ m₀ z =
      ω*bflPhysicalStripScore N M (bflNoiseDensity m₀) (bflNoiseZeta N M γ m₀)
        (w,(a,b),σ) z := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hW : 0<bflSignedWeight M w.length (escapeCount w) := by unfold bflSignedWeight; positivity
  have hZ : 0<bflNoiseZeta N M γ m₀ z.index := by unfold bflNoiseZeta; positivity
  have hS : 0<bflTemplateScale N (bflNoiseDensity m₀ z.index) (bflWordState w) :=
    bflTemplateScale_pos _ _ hN hp _
  have hV : 0<bflTemplateScale N (bflNoiseDensity m₀ z.index) (bflWordState w.dropLast) :=
    bflTemplateScale_pos _ _ hN hp _
  cases σ <;>
    simp only [bflSignedLadderLeft,bflSignedLadderRight,Bool.false_eq_true,ite_false,ite_true,
      bflNoiseScore,bflPhysicalStripScore,bflPhysicalWordCount,bflPhysicalWordScale,bflStripSign]
  all_goals
    have hs (u : List LadderLetter) : bflNoiseScale (bflWordState u) N m₀ z.index =
        bflTemplateScale N (bflNoiseDensity m₀ z.index) (bflWordState u) := rfl
    rw [hs w,hs w.dropLast]
    field_simp [hW.ne',hZ.ne',hS.ne',hV.ne']
  ring


end JSP960.RemovalTerminalLaw
