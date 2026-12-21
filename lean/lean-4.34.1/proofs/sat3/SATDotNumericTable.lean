module

public import SATDotNumericCell
public import SATDotMomentCoverage
public import SATDotMomentSlopeChoice
@[expose] public section

/-! Split the certificate into two one-axis tables and short four-corner
checks. The numerical test is independent of continuity and integration. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open Response.SAT
open Response.ER (UnitInterval)
open Finset

structure Parameters where
  C : ℤ
  S : ℤ
  pPower : ℕ
  xPower : ℕ
  a : ℤ
  b : ℤ
  eps : ℤ
deriving Inhabited

structure XTrack where
  left : ℤ
  right : ℤ
  priceLeft : ℤ
  priceRight : ℤ
  slope : ℤ
  atoms : List Axis
  panels : List ℕ
deriving Inhabited

structure PTrack where
  left : ℤ
  right : ℤ
  atoms : List Axis
deriving Inhabited

def listDot (f g : Axis→ℕ) (l r : List Axis) : ℤ :=
  ((List.zipWith (fun x y => f x * g y) l r).sum:ℤ)

def xEnds (r : XTrack) := (r.left,r.right)
def pEnds (r : PTrack) := (r.left,r.right)
def scaleX (z : Parameters) (r : XTrack) : SlopeStrip :=
  ⟨coord z.C r.left, coord z.C r.right,coeffU r.slope⟩

instance (C a b y w : ℤ) (A : Axis) : Decidable (leftOK C a b y w A) := by
  unfold leftOK rootOK
  dsimp only
  infer_instance

instance (C a b y : ℤ) (A : Axis) : Decidable (rightOK C a b y A) := by
  unfold rightOK rootOK
  dsimp only
  infer_instance

def LeftChecks (z : Parameters) (P : List Atom) (kv : List (ℕ×ℤ)) (r : XTrack) : Prop :=
  0≤r.left ∧ r.left<r.right ∧ r.right≤z.C ∧ |r.slope|≤100*U ∧
  r.atoms.length=P.length ∧ (List.zipWith (fun f g=>
    decide (leftOK z.C r.left r.right f.old f.weight g)) P r.atoms).all id=true ∧
  r.priceLeft*z.S≤(kv.map fun v=>polyLower z.S z.C r.left (r.left+r.right) v.1 v.2).sum ∧
  r.priceRight*z.S≤(kv.map fun v=>polyLower z.S z.C r.right (r.left+r.right) v.1 v.2).sum

def RightChecks (z : Parameters) (P : List Atom) (r : PTrack) : Prop :=
  0≤r.left ∧ r.left<r.right ∧ r.right≤z.C ∧
  r.atoms.length=P.length ∧ (List.zipWith (fun f g=>
    decide (rightOK z.C r.left r.right f.post g)) P r.atoms).all id=true

def SquareChecks (z : Parameters) (r : XTrack) (p : PTrack) : Prop :=
  let m := p.left+p.right
  cornerOK z.C z.pPower z.xPower z.a z.b z.eps m r.left p.left r.priceLeft r.slope
      (listDot Axis.lo Axis.lo r.atoms p.atoms) ∧
  cornerOK z.C z.pPower z.xPower z.a z.b z.eps m r.left p.right r.priceLeft r.slope
      (listDot Axis.lo Axis.hi r.atoms p.atoms) ∧
  cornerOK z.C z.pPower z.xPower z.a z.b z.eps m r.right p.left r.priceRight r.slope
      (listDot Axis.hi Axis.lo r.atoms p.atoms) ∧
  cornerOK z.C z.pPower z.xPower z.a z.b z.eps m r.right p.right r.priceRight r.slope
      (listDot Axis.hi Axis.hi r.atoms p.atoms)

instance (z : Parameters) (P : List Atom) (kv : List (ℕ×ℤ)) (r : XTrack) :
    Decidable (LeftChecks z P kv r) := by unfold LeftChecks; infer_instance

instance (z : Parameters) (P : List Atom) (r : PTrack) :
    Decidable (RightChecks z P r) := by unfold RightChecks; infer_instance

instance (z : Parameters) (r : XTrack) (p : PTrack) : Decidable (SquareChecks z r p) := by
  unfold SquareChecks cornerOK
  dsimp only
  infer_instance

theorem xChainReal (z : Parameters) {a b : ℤ} {xs : List XTrack}
    (hC : 0<z.C) (hc : intervalChain xEnds b a xs=true) :
    Chain (coord z.C b) (coord z.C a) (xs.map (scaleX z)) := by
  have hC' : 0<(z.C:ℝ) := by exact_mod_cast hC
  induction xs generalizing a with
  | nil =>
    have h : a=b := of_decide_eq_true hc
    change coord z.C a=coord z.C b
    rw [h]
  | cons r rs ih =>
    have h := Bool.and_eq_true_iff.mp hc
    have hr : r.left=a ∧ a<r.right := of_decide_eq_true h.1
    refine ⟨?_,?_,ih h.2⟩
    · dsimp [scaleX]; rw [hr.1]
    · exact div_lt_div_of_pos_right (by exact_mod_cast hr.2) hC'

theorem xSlope (z : Parameters) (P : List Atom) (kv : List (ℕ×ℤ)) {r : XTrack}
    (h : LeftChecks z P kv r) : |(scaleX z r).slope|≤100 := by
  rcases h with ⟨_,_,_,hs,_,_,_,_⟩
  change |(r.slope:ℝ)/10^12|≤100
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^12)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
  exact_mod_cast hs


def atomChecks (P : List Atom) : Bool :=
  P.all fun f => decide (0≤f.old ∧ f.old<Q ∧ 0≤f.post ∧ f.post≤Q ∧ 0≤f.weight)

def rowTest (z : Parameters) (P : List Atom) (kv : List (ℕ×ℤ))
    (ps : ℕ → PTrack) (r : XTrack) : Bool :=
  decide (LeftChecks z P kv r) &&
  intervalChain (fun i=>pEnds (ps i)) z.C 0 r.panels &&
  r.panels.all (fun i=>decide (SquareChecks z r (ps i)))

theorem rowTest_read {z : Parameters} {P : List Atom} {kv : List (ℕ×ℤ)}
    {ps : ℕ→PTrack} {r : XTrack}
    (h : rowTest z P kv ps r=true)
    (hP : ∀ i∈r.panels, RightChecks z P (ps i)) :
    LeftChecks z P kv r ∧ intervalChain (fun i=>pEnds (ps i)) z.C 0 r.panels=true ∧
      ∀ i∈r.panels, RightChecks z P (ps i) ∧ SquareChecks z r (ps i) := by
  unfold rowTest at h
  have h₁ := Bool.and_eq_true_iff.mp h
  have h₂ := Bool.and_eq_true_iff.mp h₁.1
  exact ⟨of_decide_eq_true h₂.1,h₂.2,
    fun i hi => ⟨hP i hi,of_decide_eq_true ((List.all_eq_true.mp h₁.2) i hi)⟩⟩

theorem rightRead (z : Parameters) (P : List Atom) (ps : Array PTrack)
    (hc : ps.toList.all (fun p=>decide (RightChecks z P p)) = true)
    (i : ℕ) (hi : i<ps.size) : RightChecks z P (ps[i]?.getD default) := by
  have hj : i < ps.toList.length := by simpa using hi
  have hm := (List.all_eq_true.mp hc) (ps.toList[i]'hj) (List.getElem_mem hj)
  simpa [Array.getElem?_eq_getElem hi] using (of_decide_eq_true hm)

#print axioms rowTest_read
#print axioms rightRead

#print axioms xChainReal
#print axioms xSlope
end Response.SATSign.DotMoment.NumericAxis

