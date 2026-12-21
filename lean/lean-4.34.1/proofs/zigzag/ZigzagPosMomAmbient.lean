module

public import ZigzagPosMomSigned
public import ZigzagShadowProduct
@[expose] public section

/-! Ambient probability weights normalized by the common single
benchmark. Signed fields cause at most a factor two for the small
queries used in both repairs and the one-sided screen. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def ambientMass (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (G : Graph n) :=
  ambient h b k f P G / Fintype.card (Graph n) / highGraphSingleBenchmark x k b f

def ηBound (x b k : ℕ) := fBound x b+2*edgeCap x b (zcap x b k)

theorem ambient_total (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) :
    (∑ G, ambientMass h b k f P G) =
      finiteMean (integratedHighWeight (b:=b) (k:=k) P (rawTilt x f))/highGraphSingleBenchmark x k b f := by
  unfold ambientMass ambient
  rw [← sum_div,← sum_div,← project_mean h]
  rfl

theorem ambient_nonneg (h : V.card = x) (hb : 0 < b) (s : topTilt x k b < 1)
    (f : ℕ) (P : Finset (Block x)) (G : Graph n) : 0 ≤ ambientMass h b k f P G := by
  have e := mix_bounds hb k P (rawTilt x f) (project h G)
  exact div_nonneg (div_nonneg (e.1.trans e.2) (by positivity))
    (by unfold highGraphSingleBenchmark; positivity [sub_pos.mpr s])

theorem ambient_support (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (G : Graph n)
    (g : ¬Disjoint G.val ((internal P).map (edge h))) : ambient h b k f P G = 0 := by
  have m := lift_miss h (internal P) G
  have zero : Zigzag.miss (internal P) (project h G) = 0 := by rw [← m,Zigzag.miss,ite_eq_right g]
  unfold ambient integratedHighWeight markMean
  refine sum_eq_zero fun a _ => ?_
  simp only [highMarkedTerm,MarkedTerm.weight,fieldTerm,zero,zero_mul,mul_zero]

structure Absent (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (ε : ℝ) : Prop where
  positive : 0 < highGraphSingleBenchmark x k b f
  nn : ∀ G, 0 ≤ ambientMass h b k f P G
  total : ∑ G, ambientMass h b k f P G ≤ exp ε
  absent : ∀ S : ER.Edges n, S ⊆ ER.pairs n →
    (∑ G, ambientMass h b k f P G * Zigzag.miss S G) ≤
      exp (ηBound x b k*S.card+ε)/(2:ℝ)^(S \ (internal P).map (edge h)).card
  short : ∀ S : ER.Edges n, S ⊆ ER.pairs n → S.card ≤ b.choose 2 →
    (∑ G, ambientMass h b k f P G * Zigzag.miss S G) ≤
      2/(2:ℝ)^(S \ (internal P).map (edge h)).card

theorem Absent.localBound {h : V.card = x} {ε : ℝ} (a : Absent h b k f P ε) :
    LocalAbsence b ((internal P).map (edge h)) (fun G => ambientMass h b k f P G/2) := by
  refine ⟨fun G => div_nonneg (a.nn G) (by norm_num),?_⟩
  intro S leg d small
  have e := a.short S leg small
  rw [Finset.sdiff_eq_self_of_disjoint d] at e
  simp only [Zigzag.miss,mul_ite,mul_one,mul_zero,← sum_filter] at e
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

#print axioms Absent.localBound
end CountGate

end Response.Zigzag.Replica.FibreRepair
