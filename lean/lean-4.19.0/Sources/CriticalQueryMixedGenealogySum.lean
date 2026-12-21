module

public import CriticalQueryPerronArmSums
public import CriticalQueryTripleSupport
public import CriticalQueryBoundedDepthTripleLedger
@[expose] public section

/-!
# Integrate all the clean ordinary legs of a three-mark private genealogy
A source can use every previously summed host label. This is essential:
the third mark can branch from one of the two already marked paths.
The mixed terminal arm is moved to the innermost sum only when its
private coordinates are disjoint from all other retained arms.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def walkEval (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (m : ℕ) (x : V)
    (pay : V→ℝ) : ℝ :=
  ∑ w : Path V m, walkWeight G p m x w*pay (terminalLabel m x w)

omit [DecidableEq V] in
theorem walkEval_le_uniform (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (hp : 0≤p) (hν : 0≤ν) (φ : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (h0 : ∀ x, 1/2≤φ x) (h2 : ∀ x, φ x≤2) (m : ℕ) (x : V)
    (f : V→ℝ) (P : ℝ) (hP : 0≤P) (hf : ∀ z, f z≤P) :
    walkEval G p m x f ≤ (4*ν^m)*P := by
  unfold walkEval
  have hA := sum_le_sum (s := (univ : Finset (Path V m))) (fun w _ =>
    mul_le_mul_of_nonneg_left (hf (terminalLabel m x w)) (walkWeight_nonneg G p hp m x w))
  rw [← sum_mul] at hA
  exact hA.trans (mul_le_mul_of_nonneg_right
    (private_walk_mass_le G p ν hp hν φ hφ h0 h2 m x) hP)

/-- Arbitrary ordered ordinary legs; the source is any previously retained
ancestor or any fixed root. Dropping invalid structural cases only adds
nonnegative terms; legitimate cases were charged once per coordinate. -/
def genealogyEval (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (source : ℕ→List V→V) (pay : List V→ℝ) :
    List ℕ→ℕ→List V→ℝ
  | [],_,hs => pay hs
  | m::ms,j,hs =>
      walkEval G p m (source j hs) (fun z => genealogyEval G p source pay ms (j+1) (z::hs))

omit [DecidableEq V] in
theorem genealogyEval_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (hp : 0≤p) (hν : 0≤ν) (φ : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (h0 : ∀ x, 1/2≤φ x) (h2 : ∀ x, φ x≤2) (source : ℕ→List V→V) (pay : List V→ℝ)
    (P : ℝ) (hP : 0≤P) (hpay : ∀ L, pay L≤P) (ls : List ℕ) (j : ℕ) (hs : List V) :
    genealogyEval G p source pay ls j hs ≤ (4:ℝ)^ls.length*ν^ls.sum*P := by
  induction ls generalizing j hs with
  | nil => simpa [genealogyEval] using hpay hs
  | cons l ls ih =>
    change walkEval G p l (source j hs) (fun z => genealogyEval G p source pay ls (j+1) (z::hs)) ≤ _
    have hb := walkEval_le_uniform G p ν hp hν φ hφ h0 h2 l (source j hs) _
      ((4:ℝ)^ls.length*ν^ls.sum*P) (by positivity) (fun z => ih (j+1) (z::hs))
    apply hb.trans_eq
    simp only [List.length_cons,List.sum_cons,pow_succ,pow_add]
    ring

/-- A complete fixed-topology positive sum bound. For any legitimate
choice of the four ordinary legs, the last active endpoint can be
averaged against a fresh long Perron row. Its other labels are *exact*
rather than averaged or supposed independent. -/
theorem mixed_genealogyEval_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν ω : ℝ) (φ : V→ℝ) (hp : 0≤p) (hν : 0≤ν) (hω : 0≤ω) (hφpos : 0<hostDot φ φ)
    (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (h0 : ∀ x, 1/2≤φ x) (h2 : ∀ x, φ x≤2)
    (N Δ B : ℝ) (hN : 0<N) (hNφ : N≤hostDot φ φ) (hΔ : 0≤Δ) (hB0 : 0≤B)
    (hdeg : ∀ z, degreeReal G z≤Δ) (hB : ∀ x y, codegreeOff G x y≤B)
    (l : ℕ) (hmix : ω^l≤ν^l/N)
    (source : ℕ→List V→V) (a b c : List V→V)
    (ls : List ℕ) (j : ℕ) (hs : List V) :
    genealogyEval G p source (fun L => walkEval G p l (a L)
      (fun z => thirdCodegree G z (b L) (c L))) ls j hs ≤
      (4:ℝ)^ls.length*ν^(ls.sum+l)*(5*Δ*B/N) := by
  have hM (L : List V) :
      walkEval G p l (a L) (fun z => thirdCodegree G z (b L) (c L))≤(5*ν^l/N)*Δ*B :=
    private_mixed_first_mark G p ν ω φ hφpos hν hω hφ hcontract
      (fun x => (by norm_num : (0:ℝ)≤1/2).trans (h0 x)) h2 N Δ B hN hNφ hΔ hB0
      hdeg hB l hmix (a L) (b L) (c L)
  apply (genealogyEval_le G p ν hp hν φ hφ h0 h2 source _
    ((5*ν^l/N)*Δ*B) (by positivity) hM ls j hs).trans_eq
  rw [pow_add]
  ring

#print axioms genealogyEval_le
#print axioms mixed_genealogyEval_le
end
end JSP960.CriticalQuery.FixedSample
