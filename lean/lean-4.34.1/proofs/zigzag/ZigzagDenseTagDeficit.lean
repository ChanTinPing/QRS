module

public import ZigzagRetainedIntensity
public import Response.Zigzag.Generic
@[expose] public section

/-! Baseline mass of the labels excluded by the retained rule. Two
forced edges use three or four vertices, so this cost is of second order. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def forcedDegree (R : ER.Edges n) (v : Fin n) : ℕ :=
  (R.filter (fun e => v ∈ Hazard.ends e)).card

theorem fairSupportIntensity_le (z : Label n b → ℝ) {zmax : ℝ} (zbound : ∀ s, z s ≤ zmax)
    {q : ℕ} (S : Finset (Fin n)) (subset_size : q ≤ S.card) (qb : q ≤ b) (bn : b ≤ n) (zp : 0 ≤ zmax) :
    (∑ s ∈ univ.filter (fun s : Label n b => S ⊆ s.val), fairTagged z s) ≤
      expected n b*zmax*((b:ℝ)/n)^q := by
  unfold fairTagged
  have bound := Hazard.fixed_bound (S:=S) subset_size qb bn
  refine (sum_le_sum (g:=fun _ => zmax/(2:ℝ)^(b.choose 2)) fun s _ =>
    div_le_div_of_nonneg_right (zbound s) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ = zmax*Hazard.fixed b S := by unfold Hazard.fixed; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound zp).trans_eq (by ring)

theorem fairIntensity_le (z : Label n b → ℝ) {zmax : ℝ} (zbound : ∀ s, z s ≤ zmax)
    (bn : b ≤ n) (zp : 0 ≤ zmax) :
    fairIntensity z ≤ expected n b*zmax := by
  simpa only [Finset.empty_subset,filter_true,pow_zero,mul_one,fairIntensity] using
    (fairSupportIntensity_le z zbound (q:=0) ∅ (Nat.zero_le _) (Nat.zero_le _) bn zp)

theorem fairForcedIntensity_le (R : ER.Edges n) (legal : R ⊆ ER.pairs n)
    (z : Label n b → ℝ) {zmax : ℝ} (zbound : ∀ s, z s ≤ zmax) (hb : 2 ≤ b) (bn : b ≤ n) (zp : 0 ≤ zmax) :
    (∑ e ∈ R, fairEdgeIntensity z e) ≤ (R.card:ℝ)*(expected n b*zmax*((b:ℝ)/n)^2) := by
  refine (sum_le_sum (g:=fun _ => expected n b*zmax*((b:ℝ)/n)^2) fun e he => ?_).trans_eq ?_
  · have eq (s : Label n b) : e ∈ inside s.val ↔ Hazard.ends e ⊆ s.val :=
      ⟨Hazard.end_sub,fun h => Residue.smaller h (Hazard.end_inside (legal he))⟩
    unfold fairEdgeIntensity
    simp only [eq]
    exact fairSupportIntensity_le z zbound (Hazard.ends e) (Hazard.end_size (legal he)).ge hb bn zp
  · rw [sum_const,nsmul_eq_mul]

private theorem pairDegree_le (R : ER.Edges n)
    (e : Fin n × Fin n) (he : e ∈ ER.pairs n) {D : ℕ} (degree : ∀ v, forcedDegree R v ≤ D) :
    ((R.erase e).filter (fun f => ¬ Disjoint (Hazard.ends e) (Hazard.ends f))).card ≤ 2*D := by
  have sub : ((R.erase e).filter (fun f => ¬ Disjoint (Hazard.ends e) (Hazard.ends f))) ⊆
      (Hazard.ends e).biUnion (fun v => R.filter (fun f => v ∈ Hazard.ends f)) := by
    intro f hf
    obtain ⟨v,hv,ht⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hf).1,ht⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (g:=fun _ => D) fun v _ => degree v).trans_eq ?_))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,Hazard.end_size he]

private theorem sum_biUnion_le_of_nonneg {I A : Type} [DecidableEq A] (S : Finset I) (family : I → Finset A)
    (f : A → ℝ) (nn : ∀ a, 0 ≤ f a) :
    (∑ a ∈ S.biUnion family, f a) ≤ ∑ i ∈ S, ∑ a ∈ family i, f a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have u := sum_union_inter (s₁:=family i) (s₂:=T.biUnion family) (f:=f)
    linarith only [u,ih,sum_nonneg (s:=family i ∩ T.biUnion family) (fun a _ => nn a)]

set_option maxHeartbeats 600000 in
theorem denseTagDeficit_le (R : ER.Edges n) (legal : R ⊆ ER.pairs n)
    (z : Label n b → ℝ) {zmax : ℝ} (nn : ∀ s, 0 ≤ z s ∧ z s ≤ zmax) (zp : 0 ≤ zmax)
    (hb : 4 ≤ b) (bn : b ≤ n) (D : ℕ) (degree : ∀ v, forcedDegree R v ≤ D) :
    (∑ s ∈ univ.filter (fun s => ¬ retained R s), fairTagged z s) ≤
      expected n b*zmax*((R.card:ℝ)*(2*D)*((b:ℝ)/n)^3 + (R.card:ℝ)^2*((b:ℝ)/n)^4) := by
  let g := fairTagged z
  let H (e f : Fin n × Fin n) := (univ : Finset (Label n b)).filter (fun s =>
    Hazard.ends e ∪ Hazard.ends f ⊆ s.val)
  let W (e : Fin n × Fin n) := (R.erase e).filter (fun f => ¬ Disjoint (Hazard.ends e) (Hazard.ends f))
  let V (e : Fin n × Fin n) := (R.erase e).filter (fun f => Disjoint (Hazard.ends e) (Hazard.ends f))
  let M := expected n b*zmax
  let x := (b:ℝ)/n
  have gn (s : Label n b) : 0 ≤ g s := by unfold g fairTagged; positivity [(nn s).1]
  have Mn : 0 ≤ M := by unfold M expected; positivity
  have xn : 0 ≤ x := by unfold x; positivity
  have cover : (univ.filter (fun s : Label n b => ¬ retained R s)) ⊆
      R.biUnion (fun e => (R.erase e).biUnion (H e)) := by
    intro s hs
    have h : 1 < (inside s.val ∩ R).card := Nat.lt_of_not_ge (mem_filter.mp hs).2
    obtain ⟨e,he,f,hf,neq⟩ := one_lt_card.mp h
    exact mem_biUnion.mpr ⟨e,(mem_inter.mp he).2,mem_biUnion.mpr
      ⟨f,mem_erase.mpr ⟨neq.symm,(mem_inter.mp hf).2⟩,mem_filter.mpr ⟨mem_univ _,
        union_subset (Hazard.end_sub (mem_inter.mp he).1) (Hazard.end_sub (mem_inter.mp hf).1)⟩⟩⟩
  have group (e : Fin n × Fin n) (he : e ∈ R) :
      (∑ f ∈ R.erase e, ∑ s ∈ H e f, g s) ≤
        (2*(D:ℝ))*(M*x^3)+(R.card:ℝ)*(M*x^4) := by
    have id : (∑ f ∈ R.erase e, ∑ s ∈ H e f, g s) =
        (∑ f ∈ W e, ∑ s ∈ H e f, g s)+(∑ f ∈ V e, ∑ s ∈ H e f, g s) := by
      unfold W V
      rw [add_comm,sum_filter_add_sum_filter_not]
    rw [id]
    apply add_le_add
    · refine (sum_le_sum (g:=fun _ => M*x^3) (fun f hf => ?_)).trans ?_
      · have fe := mem_erase.mp (mem_filter.mp hf).1
        exact fairSupportIntensity_le z (fun s => (nn s).2) _ (Hazard.triple (legal he) (legal fe.2) fe.1.symm)
          (by omega) bn zp
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairDegree_le R e (legal he) degree) (by positivity)
    · refine (sum_le_sum (g:=fun _ => M*x^4) (fun f hf => ?_)).trans ?_
      · have dis := mem_filter.mp hf
        have fe := mem_erase.mp dis.1
        have sz : (Hazard.ends e ∪ Hazard.ends f).card = 4 := by
          rw [card_union_of_disjoint dis.2,Hazard.end_size (legal he),Hazard.end_size (legal fe.2)]
        exact fairSupportIntensity_le z (fun s => (nn s).2) _ sz.ge hb bn zp
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ((filter_subset _ _).trans (erase_subset _ _))) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg cover (fun s _ _ => gn s)).trans ?_
  refine (sum_biUnion_le_of_nonneg R _ g gn).trans ?_
  refine (sum_le_sum (g:=fun e => ∑ f ∈ R.erase e, ∑ s ∈ H e f, g s) fun _ _ =>
    sum_biUnion_le_of_nonneg _ _ g gn).trans ?_
  refine (sum_le_sum (fun e he => group e he)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Response.Zigzag.Replica.FibreRepair
