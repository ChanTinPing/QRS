import BookPrivateCavityLinkWalk
import RemovalTerminalLawEarlyTrackingInduced

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem card_biUnion_upper {I J : Type*} [DecidableEq J] (s : Finset I)
    (A : I → Finset J) : (s.biUnion A).card ≤ ∑ i ∈ s, (A i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem card_biUnion_pair_lower {I J : Type*} [DecidableEq J] (s : Finset I)
    (A : I → Finset J) (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (∑ i ∈ s, (A i).card) ≤ (s.biUnion A).card + s.card^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrest := ih (fun j hj k hk hne => hpair j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk) hne)
    have hInt : (A i ∩ s.biUnion A).card ≤ s.card := by
      have hEq : A i ∩ s.biUnion A = s.biUnion (fun j => A i ∩ A j) := by
        ext x
        simp only [Finset.mem_inter,Finset.mem_biUnion]
        tauto
      rw [hEq]
      exact (card_biUnion_upper s _).trans (by
        simpa using Finset.sum_le_sum (fun j hj => hpair i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))))
    have hCards := Finset.card_union_add_card_inter (A i) (s.biUnion A)
    rw [Finset.biUnion_insert,Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
    nlinarith only [hCards,hInt,hrest,Nat.zero_le s.card]

def edgeHitChoices (os : Finset Offer) (e : Edge) : Finset Offer :=
  os.filter (fun a => e ∈ a.edges)

theorem edgeHitChoices_pair (os : Finset Offer) {e f : Edge} (hne : e ≠ f) :
    (edgeHitChoices os e ∩ edgeHitChoices os f).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_inter,edgeHitChoices,Finset.mem_filter] at ha hb
  exact JSP960.RemovalTerminalLaw.offer_eq_of_two_edges hne ha.1.2 ha.2.2 hb.1.2 hb.2.2

noncomputable def motifKiller (os : Finset Offer) (required : Finset Edge) : Finset Offer :=
  os.filter fun a => ∃ e ∈ required, e ∈ a.edges

theorem motifKiller_exact_union (os : Finset Offer) (required : Finset Edge) :
    motifKiller os required = required.biUnion (edgeHitChoices os) := by
  ext a
  simp [motifKiller,edgeHitChoices,Finset.mem_biUnion]
  tauto

theorem motifKiller_count (os : Finset Offer) (required : Finset Edge) :
    (motifKiller os required).card ≤ ∑ e ∈ required, (edgeHitChoices os e).card ∧
    (∑ e ∈ required, (edgeHitChoices os e).card) ≤
      (motifKiller os required).card + required.card^2 := by
  rw [motifKiller_exact_union]
  exact ⟨card_biUnion_upper required _, card_biUnion_pair_lower required _
    (fun _ _ _ _ hne => edgeHitChoices_pair os hne)⟩


section Motif
open JSP960.RemovalTerminalLaw

variable {U : Type*} [DecidableEq U]

noncomputable def motifLive (all : Finset U) (req : U → Finset Edge) (g : Graph) : Finset U :=
  all.filter (fun a => req a ⊆ g.toFinset)

noncomputable def motifLoss (all : Finset U) (req : U → Finset Edge) (g : Graph)
    (offer : Offer) : ℕ :=
  ((motifLive all req g).filter (fun a => ∃ e ∈ req a, e ∈ offer.edges)).card

omit [DecidableEq U] in
theorem motifLive_after (all : Finset U) (req : U → Finset Edge)
    (g : Graph) (hg : g.Nodup) (offer : Offer) :
    (motifLive all req (removeOffer g offer)).card + motifLoss all req g offer =
      (motifLive all req g).card := by
  have h : motifLive all req (removeOffer g offer) =
      (motifLive all req g).filter (fun a => ¬∃ e ∈ req a, e ∈ offer.edges) := by
    ext a
    simp only [motifLive, Finset.mem_filter, Finset.subset_iff,List.mem_toFinset,removed_edge_mem_iff g hg,
      forall_exists_index,not_and]
    constructor
    · rintro ⟨ha,hr⟩
      exact ⟨⟨ha,fun e h => (hr h).1⟩,fun ⟨e,he,ht⟩ => (hr he).2 ht⟩
    · rintro ⟨⟨ha,hr⟩,hh⟩
      exact ⟨ha,fun e h => ⟨hr h,fun ht => hh ⟨e,h,ht⟩⟩⟩
  rw [h,motifLoss]
  rw [Nat.add_comm]
  exact Finset.filter_card_add_filter_neg_card_eq_card
    (s := motifLive all req g) (fun a => ∃ e ∈ req a, e ∈ offer.edges)

omit [DecidableEq U] in
theorem motifLoss_sum_exact (all : Finset U) (req : U → Finset Edge)
    (g : Graph) (os : Finset Offer) :
    (∑ t ∈ os, motifLoss all req g t) =
      ∑ a ∈ motifLive all req g, (motifKiller os (req a)).card := by
  unfold motifLoss motifKiller
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

omit [DecidableEq U] in
theorem motifLoss_sum_bounds (all : Finset U) (req : U → Finset Edge)
    (g : Graph) (os : Finset Offer) (b : ℕ) (lo hi : ℝ)
    (hsize : ∀ a ∈ motifLive all req g, (req a).card = b)
    (hLo : ∀ e ∈ g.toFinset, lo ≤ ((edgeHitChoices os e).card : ℝ))
    (hHi : ∀ e ∈ g.toFinset, ((edgeHitChoices os e).card : ℝ) ≤ hi) :
    ((motifLive all req g).card : ℝ) * (b*lo-b^2) ≤ ∑ t ∈ os, (motifLoss all req g t : ℝ) ∧
      (∑ t ∈ os, (motifLoss all req g t : ℝ)) ≤ ((motifLive all req g).card : ℝ) * (b*hi) := by
  have hsum := congrArg (fun v : ℕ => (v:ℝ)) (motifLoss_sum_exact all req g os)
  push_cast at hsum
  rw [hsum]
  have hlocal (a : U) (ha : a ∈ motifLive all req g) :
      (b*lo-b^2) ≤ (motifKiller os (req a)).card ∧ (motifKiller os (req a)).card ≤ b*hi := by
    have he (e : Edge) (he : e ∈ req a) : e ∈ g.toFinset := (Finset.mem_filter.mp ha).2 he
    have h1 := Finset.sum_le_sum (fun e he' => hLo e (he e he'))
    have h2 := Finset.sum_le_sum (fun e he' => hHi e (he e he'))
    rw [Finset.sum_const,nsmul_eq_mul,hsize a ha] at h1 h2
    obtain ⟨hu,hl⟩ := motifKiller_count os (req a)
    have hu' : ((motifKiller os (req a)).card : ℝ) ≤ ∑ e ∈ req a, ((edgeHitChoices os e).card : ℝ) := by exact_mod_cast hu
    have hl' : (∑ e ∈ req a, ((edgeHitChoices os e).card : ℝ)) ≤
        ((motifKiller os (req a)).card : ℝ) + (b:ℝ)^2 := by rw [← hsize a ha]; exact_mod_cast hl
    exact ⟨by linarith,hu'.trans h2⟩
  constructor
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun a ha => (hlocal a ha).1)
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun a ha => (hlocal a ha).2)


noncomputable def motifDrift (all : Finset U) (req : U → Finset Edge) (g : Graph) (os : Finset Offer) : ℝ :=
  (∑ t ∈ os, (motifLoss all req g t : ℝ))/(os.card:ℝ)

omit [DecidableEq U] in
theorem motifLive_normalized_step (all : Finset U) (req : U → Finset Edge)
    (g : Graph) (hg : g.Nodup) (offer : Offer) (b : ℕ) (m : ℝ) (hm : 3 < m) :
    let Y := ((motifLive all req g).card : ℝ)
    let Δ := (motifLoss all req g offer : ℝ)
    ((motifLive all req (removeOffer g offer)).card : ℝ) / (m-3)^b - Y/m^b =
      (Y*(1 - ((m-3)/m)^b) - Δ)/(m-3)^b := by
  dsimp only
  have hmt : (0:ℝ) < m := by linarith
  have hmt' : (0:ℝ) < m-3 := sub_pos.mpr hm
  have h := motifLive_after all req g hg offer
  have hReal : ((motifLive all req (removeOffer g offer)).card : ℝ) + (motifLoss all req g offer : ℝ) =
      (motifLive all req g).card := by exact_mod_cast h
  rw [show ((motifLive all req (removeOffer g offer)).card : ℝ) =
     (motifLive all req g).card - (motifLoss all req g offer : ℝ) by linarith]
  rw [div_pow]
  field_simp [hmt.ne',hmt'.ne']
  ring

omit [DecidableEq U] in
theorem motif_loss_mgf (all : Finset U) (req : U → Finset Edge) (g : Graph) (os : Finset Offer)
    (hOs : os.Nonempty) {J : ℝ} (hJ : 0 < J)
    (hLoss : ∀ a ∈ os, (motifLoss all req g a : ℝ) ≤ J) (θ : ℝ) :
    let d := motifDrift all req g os
    (∑ t ∈ os, Real.exp (θ*((motifLoss all req g t : ℝ)-d)))/(os.card:ℝ) ≤
      Real.exp (((Real.exp (θ*J)-1)/J-θ)*d) := by
  let X (t : Offer) : ℝ := 3/J*(motifLoss all req g t : ℝ)
  let d := motifDrift all req g os
  have hX (t : Offer) (ht : t ∈ os) : 0 ≤ X t ∧ X t ≤ 3 := by
    have hp : 0 ≤ 3/J := div_nonneg (by norm_num) hJ.le
    refine ⟨mul_nonneg hp (Nat.cast_nonneg _), (mul_le_mul_of_nonneg_left (hLoss t ht) hp).trans_eq ?_⟩
    field_simp [hJ.ne']
  have hb := bounded_three_average_mgf os hOs X hX (θ*J/3)
  dsimp only at hb
  have he : (∑ t ∈ os, X t)/(os.card:ℝ) = 3/J*d := by
    simp only [X, ← Finset.mul_sum, mul_div_assoc]
    rfl
  rw [he] at hb
  have hArg (t : Offer) : θ*J/3*(X t-(3/J)*d) =
      θ*((motifLoss all req g t : ℝ)-d) := by
    unfold X
    field_simp [hJ.ne']
    ring
  simp_rw [hArg] at hb
  change _ ≤ _
  apply hb.trans_eq
  congr 1
  rw [trackedPsi]
  rw [show 3*(θ*J/3) = θ*J by ring]
  field_simp [hJ.ne']
  ring

end Motif

end JSP960.BookPrivateCavity

