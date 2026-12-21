module

public import ZigzagPosMomRatio
@[expose] public section

/-! Actual weighted graph laws for the count tests. The common
centering cancels exactly in a normalized Laplace ratio. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ}

abbrev Mark (x b : ℕ) := MarkedTerm x (Label x b)
def sets (s : Label x b) := inside s.val

def term (env : Bool) (m : Mark x b) :=
  if env then m.envelope sets else m.weight sets

def hits (env : Bool) (m : Mark x b) (G : Graph x) :=
  if env then m.keptHits sets G + pad env m.forced m.tag else MarkedTerm.fullHits (sets (b:=b)) G

def sample (env : Bool) (m : Mark x b) (G : Graph x) :=
  (hits env m G-expected x b)/√(expected x b)

theorem term_nn (env : Bool) (m : Mark x b) (G : Graph x) : 0 ≤ term env m G := by
  cases env
  · exact MarkedTerm.weight_nonneg ..
  · exact MarkedTerm.envelope_nn ..

theorem generic_eq (R : ER.Edges x) (hb : 3 ≤ b) :
    genericTags R (univ : Finset (Label x b)) sets = univ.filter (retained R) := by
  ext s
  unfold genericTags forcedTags
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  intro hs
  have h : (inside s.val ∩ R).card ≤ 1 := (mem_filter.mp hs).2
  apply mem_filter.mpr
  refine ⟨?_,h⟩
  apply (@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr
  refine ⟨mem_univ _,fun hs' => ?_⟩
  have sub : inside s.val ⊆ R := (mem_filter.mp hs').2
  rw [inter_eq_left.mpr sub,inside_size,(mem_powersetCard.mp s.property).2] at h
  have e := Nat.choose_mono 2 hb
  norm_num at e
  omega

def normal (m : Mark x b) :=
  exp (m.center+(∑ e ∈ ER.pairs x, m.field e)/2)*(Fintype.card (Graph x):ℝ)

theorem term_total (env : Bool) (m : Mark x b) (hb : 3 ≤ b) :
    (∑ G, term env m G) = normal m * rawMass env m.forced m.field m.tag := by
  have p : 0 < (Fintype.card (Graph x):ℝ) := by positivity
  cases env
  · simp only [term,Bool.false_eq_true,ite_false,MarkedTerm.weight,rawMass,taggedGraphMass,
      normal,← mul_sum]
    rw [exp_add,neg_div,exp_neg]
    field_simp
    rfl
  · simp only [term,ite_true,MarkedTerm.envelope,rawMass,taggedEnvelopeMass,taggedGraphMass,
      normal,← mul_sum,generic_eq _ hb]
    rw [exp_sub,exp_add,neg_div,exp_neg,exp_neg]
    field_simp
    exact mul_comm _ _

theorem normal_pos (m : Mark x b) : 0 < normal m := by unfold normal; positivity

theorem total_pos (env : Bool) (m : Mark x b) (hb : 3 ≤ b) : 0 < ∑ G, term env m G := by
  rw [term_total env m hb]
  exact mul_pos (normal_pos _) (rawMass_pos ..)

def graphLaw (env : Bool) (m : Mark x b) (hb : 3 ≤ b) : Law :=
  Law.ofMass (fun G => term env m G/(∑ H, term env m H)) (sample env m)
    (fun G => div_nonneg (term_nn ..) (total_pos env m hb).le)
    (by rw [← sum_div,div_self (total_pos env m hb).ne'])

theorem graphLaw_apply (env : Bool) (m : Mark x b) (hb : 3 ≤ b) (f : ℝ → ℝ) :
    (graphLaw env m hb).ev f = (∑ G, term env m G * f (sample env m G))/(∑ G, term env m G) := by
  simp only [graphLaw,Law.ofMass,div_mul_eq_mul_div,← sum_div]

theorem term_shift (env : Bool) (m : Mark x b) (s : ℝ) (G : Graph x) :
    term env m G*test s (sample env m G) =
      exp (scoreShift x b s*(expected x b-pad env m.forced m.tag))*term env (m.shifted (scoreShift x b s)) G := by
  have e : term env (m.shifted (scoreShift x b s)) G =
      exp (-scoreShift x b s*(hits env m G-pad env m.forced m.tag))*term env m G := by
    cases env
    · rw [show pad false m.forced m.tag = 0 by rfl,sub_zero]
      exact MarkedTerm.weight_shift ..
    · unfold hits
      simp only [ite_true,add_sub_cancel_right]
      exact MarkedTerm.envelope_shift ..
  rw [e,← mul_assoc,← exp_add,mul_comm]
  unfold test
  congr 2
  unfold scoreShift sample
  ring

theorem graphLaw_test (env : Bool) (m : Mark x b) (hb : 3 ≤ b) (s : ℝ) :
    let t := scoreShift x b s
    (graphLaw env m hb).ev (test s) = exp (t*(expected x b-pad env m.forced m.tag) +
      log (rawMass env m.forced m.field (fun i => m.tag i+t)) -
      log (rawMass env m.forced m.field m.tag)) := by
  intro t
  rw [graphLaw_apply,exp_sub,exp_add,exp_log (rawMass_pos ..),exp_log (rawMass_pos ..)]
  simp_rw [term_shift,← mul_sum]
  rw [term_total _ _ hb,term_total _ _ hb]
  have e : normal (m.shifted t) = normal m := rfl
  rw [e]
  change exp (t*(expected x b-pad env m.forced m.tag)) * (normal m * rawMass env m.forced m.field (fun i => m.tag i+t)) /
    (normal m * rawMass env m.forced m.field m.tag) = _
  have p := normal_pos m
  field_simp

#print axioms graphLaw_test
end CountGate

end Response.Zigzag.Replica.FibreRepair
