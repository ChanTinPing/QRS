module

public import ZigzagPosMomLift
@[expose] public section

/-! Absence comparison for arbitrary ambient queries, first
pointwise in the marks and then after mark integration. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Shadow
variable {n x b k f : ℕ} {V : Block n} {Θ : ℝ}

theorem marked_absence {I : Type} [Fintype I] (m : MarkedTerm n I) (E : I → ER.Edges n)
    (nn : 0 ≤ Θ) (cap : ∀ e ∈ ER.pairs n, |m.field e| ≤ Θ) (tag : ∀ i, 0 ≤ m.tag i)
    (S : ER.Edges n) (legal : S ⊆ ER.pairs n) :
    (∑ G, m.weight E G*Zigzag.miss S G) ≤
      exp (Θ*S.card)/(2:ℝ)^(S \ m.forced).card * ∑ G, m.weight E G := by
  have r := tagged_field_absence m.forced S m.field univ E m.tag tag legal
  have h := tiltedAbsence_le_free m.forced S m.field nn legal (fun e he => cap e (legal he))
  rw [tiltedAbsence,field_normaliser_tag_ratio _ _ _ legal] at h
  have z : 0 ≤ ∑ G : Graph n, fieldTerm m.forced m.field G*tagPenalty univ E m.tag G :=
    sum_nonneg fun _ _ => by unfold fieldTerm Zigzag.miss tagPenalty; positivity
  have q := mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_right h z)) (exp_pos m.center).le
  have id (G : Graph n) : m.weight E G*Zigzag.miss S G =
      exp m.center*(fieldTerm (m.forced ∪ S) m.field G*tagPenalty univ E m.tag G) := by
    unfold MarkedTerm.weight fieldTerm
    rw [← miss_union]
    ring
  simp_rw [id]
  rw [← mul_sum]
  refine q.trans_eq ?_
  simp only [MarkedTerm.weight,← mul_sum]
  ring

def ambient (h : V.card = x) (b k f : ℕ) (P : Finset (Block x)) (G : Graph n) :=
  integratedHighWeight (b:=b) (k:=k) P (rawTilt x f) (project h G)

set_option maxHeartbeats 800000 in
theorem ambient_absence (h : V.card = x) {P : Finset (Block x)} (p : Shape P b k)
    (pf : (internal P).card = f) (hb : 2 ≤ b) (hx : b ≤ x) (small : zcap x b k ≤ 1/2)
    (S : ER.Edges n) (legal : S ⊆ ER.pairs n) :
    let η := fBound x b+2*edgeCap x b (zcap x b k)
    (∑ G, ambient h b k f P G * Zigzag.miss S G) ≤
      exp (η*S.card)/(2:ℝ)^(S \ (internal P).map (edge h)).card *
        ∑ G, ambient h b k f P G := by
  intro η
  let T := rawTilt x f
  let W (a : Fin x → Bool) := highMarkedTerm (b:=b) k P T (dup a) true
  let C := exp (η*S.card)/(2:ℝ)^(S \ (internal P).map (edge h)).card
  have cap := rawTilt_bound (hb.trans hx) p pf
  have hnη : 0 ≤ η := by
    have z := zcap_nn x b k
    unfold η edgeCap fBound expected
    positivity
  have one (a : Fin x → Bool) :
      (∑ G, (W a).weight sets (project h G)*Zigzag.miss S G) ≤
        C*∑ G, (W a).weight sets (project h G) := by
    simp_rw [← lift_weight]
    have fieldLocal : ∀ e ∈ ER.pairs x, |(W a).field e| ≤ η := by
      intro e he
      exact field_bound (k:=k) (T:=T) (Θ:=fBound x b) hb hx (dup a) true cap he
    have fieldLifted : ∀ e ∈ ER.pairs n, |(liftMark h (W a)).field e| ≤ η :=
      liftField_bound h (W a).field hnη fieldLocal
    have tagNonneg (i : Label x b) : 0 ≤ (liftMark h (W a)).tag i := by
      have d := (penalties hb small (dup a) true).2 i
      exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) (tilt_nn x k b)).trans d
    exact marked_absence (liftMark h (W a)) (liftSets h) hnη fieldLifted tagNonneg S legal
  have br : 0 < (4:ℝ)*b := by
    have q : 0 < b := by omega
    positivity
  unfold ambient integratedHighWeight markMean
  simp only [sum_mul,mul_assoc]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum,← mul_sum,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (one a) (prod_nonneg fun _ _ => (vertexMarkMass_pos br _).le)

#print axioms ambient_absence
end CountGate

end Response.Zigzag.Replica.FibreRepair
