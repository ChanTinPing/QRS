module

public import SATEnergyTwoCharges
public import SATEnergyMaskedReference
@[expose] public section

/-! Compare a true fixed reply with a possibly imperfect one-sided
reader, on arbitrary compatibility tables. The continuity constant
depends only on the bit alphabet (not on d or the report space). -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {I : Type} [Fintype I] {d n : ℕ} {Γ : SignedReports d}
set_option maxHeartbeats 550000

def legGap (h : CountableFixed d Γ) (K : HalfReader d) (s : Bool) (j : L d) :=
  jointEventTV (h.reply s j : Measure (Q d)) (K s j : Measure (Q d))

def pathError (h : CountableFixed d Γ) (K : HalfReader d) (side : Fin n → Bool)
    (w : Fin n → L d) := ∑ k, legGap h K (side k) (w k)

def gap (h : CountableFixed d Γ) (K : HalfReader d) (side : Fin n → Bool)
    (W : I → Fin n → L d) (a : I → ℝ) :=
  ∑ i,a i * pathError h K side (W i)

def inputInfo (K : HalfReader d) (side : Fin n → Bool) (W : I → Fin n → L d)
    (a : I → ℝ) := info a (fun i => repLaw K side (W i))

def Modulus (I : Type) [Fintype I] (ε C : ℝ) :=
  ∀ {d n : ℕ} {Γ : SignedReports d} (h : CountableFixed d Γ) (K : HalfReader d)
    (side : Fin n → Bool) (W : I → Fin n → L d) (a : I → ℝ),
    (∀ i,0 ≤ a i) → ∑ i,a i = 1 →
    |actualInfo h side W a - inputInfo K side W a| ≤ ε + C * gap h K side W a

theorem global_modulus (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ,0 ≤ C ∧ Modulus I ε C := by
  obtain ⟨C,hC,h⟩ := info_pi_tv I ε he
  refine ⟨C,hC,?_⟩
  intro d n Γ hb K side W a h₀ h₁
  exact h a (fun i k => (hb.reply (side k) (W i k) : Measure (Q d)))
    (fun i k => (K (side k) (W i k) : Measure (Q d))) h₀ h₁

theorem full_cap (h : CountableFixed d Γ) (K : HalfReader d) (side : Fin n → Bool)
    (W : I → Fin n → L d) (a : I → ℝ) (h₀ : ∀ i,0 ≤ a i) (h₁ : ∑ i,a i = 1) :
    |actualInfo h side W a - inputInfo K side W a| ≤ log (Fintype.card I) := by
  have hP := info_range h₀ (fun i => repLaw h.reply side (W i))
  have hQ := info_range h₀ (fun i => repLaw K side (W i))
  rw [h₁,one_mul] at hP hQ
  unfold actualInfo inputInfo
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ hQ.1 |>.trans hP.2,
    sub_le_self _ hP.1 |>.trans hQ.2⟩

structure Matches (t : Trial n (Q d)) (K : HalfReader d) (side : Fin n → Bool)
    (W : I → Fin n → L d) (B : I → Fin n → Bool) (m a : I → ℝ) : Prop where
  nn : ∀ i,0 ≤ a i
  one : ∑ i,a i = 1
  weight : ∀ i,a i = m i * Trial.weights t.x (B i) / Trial.partition B m t.x
  view : ∀ i,a i ≠ 0 → ∀ k,t.r k (B i k) = K (side k) (W i k)

variable {t : Trial n (Q d)} {K : HalfReader d} {side : Fin n → Bool}
  {W : I → Fin n → L d} {B : I → Fin n → Bool} {m a : I → ℝ}

theorem Matches.support (h : Matches t K side W B m a) (i : I) (hi : a i ≠ 0) (k : Fin n) :
    wt (t.x k) (B i k) ≠ 0 := by
  intro hz
  have hw : Trial.weights t.x (B i) = 0 := prod_eq_zero (mem_univ k) hz
  exact hi (by rw [h.weight,hw,mul_zero,zero_div])

theorem Matches.signal (h : Matches t K side W B m a) (i : I) (hi : a i ≠ 0) :
    t.signal (B i) = repLaw K side (W i) := by
  unfold Trial.signal repLaw
  congr 1
  funext k
  rw [report,ite_eq_right (h.support i hi k),h.view i hi k]

theorem info_eq_live {X : Type} [MeasurableSpace X] (P R : I → Measure X)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (R i)]
    (ha : ∀ i,0 ≤ a i) (hs : ∀ i,a i ≠ 0 → P i = R i) :
    info a P = info a R := by
  have h : Densities (Measure.sum P) a R (packets a P) := by
    have hp := packets_read ha P
    refine ⟨hp.toRows,?_⟩
    intro i S hS
    rw [hp.reads i S hS]
    by_cases hi : a i = 0
    · simp [hi]
    rw [hs i hi]
  exact (h.info_eq ha).symm

theorem Matches.identity (h : Matches t K side W B m a) :
    t.price B m = (∑ i,a i * t.cost (B i)) - inputInfo K side W a := by
  rw [t.price_balance B m a h.weight h.nn h.one]
  exact congrArg (_ - ·) (info_eq_live _ _ h.nn h.signal)

def singleDifference (Γ : SignedReports d) (side : Fin n → Bool)
    (t : Trial n (Q d)) (w : Fin n → L d) (b : Fin n → Bool) :=
  wholeCost Γ side w - t.cost b

theorem Matches.comparison (h : Matches t K side W B m a) (hb : CountableFixed d Γ)
    {δ : ℝ} (hδ : |actualInfo hb side W a - inputInfo K side W a| ≤ δ) :
    |((∑ i,a i * wholeCost Γ side (W i)) - actualInfo hb side W a) -
      ((∑ i,a i * singleDifference Γ side t (W i) (B i)) + t.price B m)| ≤ δ := by
  unfold singleDifference
  simp_rw [mul_sub,sum_sub_distrib]
  rw [h.identity,show ∀ x y z u : ℝ, (x-y) - ((x-z)+(z-u)) = u-y from
    fun x y z u => by ring,abs_sub_comm]
  exact hδ

#print axioms global_modulus
#print axioms Matches.comparison
end Response.SATModel.ReverseReport.Cavity
