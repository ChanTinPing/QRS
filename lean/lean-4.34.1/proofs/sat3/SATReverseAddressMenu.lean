module

public import SATReversePathAlphabet
public import SATReverseBareConcealment
@[expose] public section

/-! A menu gives a charge for each full shape and each *physical*
address on that shape. Irrelevant strings leave the full cell unchanged.
This makes the domination valid even without any law of large numbers
for the number of admissible paths. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory 
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem reverseRefreshBill_retain {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    (ξ : Measure A) [SigmaFinite ξ] (x : A→InteriorField)
    (ν : Measure U) (y : U→ℝ) (b : Bool) :
    reverseRefreshBill ξ x ν ν y b=0 := by
  simp only [reverseRefreshBill,paidPositiveTilt,klDiv_self,mul_zero]

structure AddressMenu (n : ℕ) (I : Type) where
  shape : I→BareShape n
  cell : ∀ i,BareConcealment n (shape i)
  code : I→List RouteDigit

namespace AddressMenu
variable {n : ℕ} {I : Type} (M : AddressMenu n I)

theorem cast_cell_read {a a' : BareShape n} (h : a=a') (c : BareConcealment n a) :
    (h ▸ c : BareConcealment n a').law = c.law := by subst a'; rfl

def read (a : BareShape n) (v : List RouteDigit) : BareConcealment n a :=
  if h : ∃ i,M.shape i=a ∧ M.code i=v then
    h.choose_spec.1 ▸ M.cell h.choose
  else BareConcealment.retain n a

theorem read_cases (a : BareShape n) (v : List RouteDigit) :
    M.read a v=BareConcealment.retain n a ∨
    ∃ i, M.shape i=a ∧ M.code i=v ∧ (M.read a v).law=(M.cell i).law := by
  unfold read
  split
  · rename_i h
    right
    refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2,?_⟩
    exact cast_cell_read h.choose_spec.1 _
  · exact Or.inl rfl

theorem one_charge (a : BareShape n) (v : List RouteDigit)
    (g : Measure (FieldWindow n)→ℝ≥0∞)
    (hz : g (finiteBareCell n a)=0) :
    g (M.read a v).law ≤ ∑' i, if v=M.code i then
      (if a=M.shape i then g (M.cell i).law else 0) else 0 := by
  rcases M.read_cases a v with h|⟨i,hs,hc,hl⟩
  · rw [h]
    exact hz.le.trans bot_le
  · refine le_trans ?_ (_root_.le_tsum (α := ENNReal) _ i)
    rw [ite_eq_left hc.symm,ite_eq_left hs.symm,hl]

theorem address_bound {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (W : ActualWordSides J) (E : ExitCode J RouteDigit) (r : List Bool) (b : J)
    (a : BareShape n) (g : Measure (FieldWindow n)→ℝ≥0∞)
    (hz : g (finiteBareCell n a)=0) :
    actualRouteRead W r b (fun _ p=>g (M.read a (E.path p)).law) ≤
      ∑' i,if a=M.shape i then g (M.cell i).law else 0 :=
  E.address_charge_le W r b _ M.code _ (fun _ _ _=>M.one_charge _ _ _ hz)

#print axioms address_bound
end AddressMenu
end Response.SATModel.ReverseReport
