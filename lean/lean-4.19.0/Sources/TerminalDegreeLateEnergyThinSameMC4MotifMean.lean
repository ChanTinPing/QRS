module

public import TerminalDegreeLateEnergyThinSameMC4Motifs
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Classical
noncomputable section

def suffixC4MotifMean (n : ℕ) (T : Finset Offer) (g : Graph) (f : (Fin n→Fin n→Bool)→ℝ) : ℝ :=
  mean (suffixLaw T g) (fun r=>f (terminalEdgeMask (c4PhaseHost n (suffixTerminal T g r))))

theorem suffixC4MotifMean_add (n : ℕ) (T : Finset Offer) (g : Graph) (f h : (Fin n→Fin n→Bool)→ℝ) :
    suffixC4MotifMean n T g (fun A=>f A+h A)=suffixC4MotifMean n T g f+suffixC4MotifMean n T g h := by
  simp only [suffixC4MotifMean,mean,mul_add,sum_add_distrib]

theorem suffixC4MotifMean_sub (n : ℕ) (T : Finset Offer) (g : Graph) (f h : (Fin n→Fin n→Bool)→ℝ) :
    suffixC4MotifMean n T g (fun A=>f A-h A)=suffixC4MotifMean n T g f-suffixC4MotifMean n T g h := by
  simp only [suffixC4MotifMean,mean,mul_sub,sum_sub_distrib]

theorem suffixC4MotifMean_mul (n : ℕ) (T : Finset Offer) (g : Graph) (q : ℝ) (f : (Fin n→Fin n→Bool)→ℝ) :
    suffixC4MotifMean n T g (fun A=>q*f A)=q*suffixC4MotifMean n T g f := by
  simp only [suffixC4MotifMean,mean,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem prefix_C4_mean_exact_motif_polynomial (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) :
    let μ := suffixC4MotifMean n T g
    let ring := fun A=>c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A b c*c4Adj01 A c d*c4Adj01 A d a)
    let path := fun A=>c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A b c*c4Adj01 A c d)
    let wedge := fun A=>c4Quad (fun a b c _=>c4Adj01 A a b*c4Adj01 A b c)
    let pair := fun A=>c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A c d)
    let edge := fun A=>c4Quad (fun a b _ _=>c4Adj01 A a b)
    let empty := fun _ : Fin n→Fin n→Bool=>c4Quad (fun _ _ _ _ : Fin n=>1)
    8*nativeTerminalC4Mean n T g p =
      μ ring-4*p*μ path+p^2*(4*μ wedge+2*μ pair)-4*p^3*μ edge+p^4*μ empty := by
  intro μ ring path wedge pair edge empty
  have h : nativeTerminalC4Mean n T g p = μ (fun A=>signedC4 (centeredAdjacency A p)) :=
    exact_suffix_c4_functional n T g p id
  rw [h,←suffixC4MotifMean_mul]
  have hF : (fun (A : Fin n→Fin n→Bool)=>8*signedC4 (centeredAdjacency A p)) =
      fun A=>ring A - (4*p)*path A + p^2*(4*wedge A + 2*pair A)-(4*p^3)*edge A+p^4*empty A := by
    funext A
    exact signedC4_exact_motif_polynomial A p
  rw [hF]
  dsimp only [μ]
  simp only [suffixC4MotifMean_mul,suffixC4MotifMean_add,suffixC4MotifMean_sub]

#print axioms prefix_C4_mean_exact_motif_polynomial
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
