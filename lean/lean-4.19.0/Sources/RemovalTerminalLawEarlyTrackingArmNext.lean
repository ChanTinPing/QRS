module

public import RemovalTerminalLawEarlyTrackingArmRoles
public import RemovalTerminalLawEarlyTrackingTriangle
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Away from the shared completion, the four tested edges are the
three of the extension triangle plus exactly one unused base arm. -/
theorem strictArm_resources_one_old_edge (e : Edge) (t u : Offer)
    (arm : Edge→Offer→Edge) (he : e∈t.edges)
    (harms : arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t)
    (ha : arm e t∈u.edges) (hd : t≠u) :
    ∃ old : Edge, old ∉ offerEdges u ∧
      armWitnessEdges e (t,u) = insert old (offerEdges u) := by
  classical
  obtain ⟨hset,hne⟩ := wedge_arms t e he
  have ht₁ : wedgeArm₁ e t∈t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  have ht₂ : wedgeArm₂ e t∈t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  rcases harms with hh|hh
  · have hu : wedgeArm₁ e t∈u.edges := hh ▸ ha
    have hno : wedgeArm₂ e t ∉ offerEdges u := fun h =>
      hd (offer_eq_of_two_edges hne ht₁ ht₂ hu ((mem_offerEdges u _).mp h))
    refine ⟨wedgeArm₂ e t,hno,?_⟩
    have hm : wedgeArm₁ e t ∈ insert (wedgeArm₂ e t) (offerEdges u) :=
      Finset.mem_insert_of_mem ((mem_offerEdges u _).mpr hu)
    unfold armWitnessEdges
    exact Finset.insert_eq_of_mem hm
  · have hu : wedgeArm₂ e t∈u.edges := hh ▸ ha
    have hno : wedgeArm₁ e t ∉ offerEdges u := fun h =>
      hd (offer_eq_of_two_edges hne ht₁ ht₂ ((mem_offerEdges u _).mp h) hu)
    refine ⟨wedgeArm₁ e t,hno,?_⟩
    unfold armWitnessEdges
    rw [Finset.insert_eq_of_mem ((mem_offerEdges u _).mpr hu)]

/-- Fixing a new tested edge r, at most one other triangle can touch a
second tested resource: that resource must be the unique unused old arm.
The extension triangle itself is separately removed by v ≠ u. -/
theorem strictArm_third_exceptional_le_one (T : Finset Offer) (g : Graph)
    (u : Offer) (r old : Edge) (hr : r∈offerEdges u) (ho : old∉offerEdges u) :
    ((trackingWedges T g r).filter (fun v => v≠u ∧
      ∃ f∈insert old (offerEdges u), f≠r ∧ f∈v.edges)).card ≤ 1 := by
  classical
  have hprove (v : Offer) (hv : v ∈ (trackingWedges T g r).filter (fun v => v≠u ∧
      ∃ f∈insert old (offerEdges u), f≠r ∧ f∈v.edges)) :
      r∈v.edges ∧ old∈v.edges := by
    obtain ⟨hvr,hne,f,hf,hfr,hfv⟩ := Finset.mem_filter.mp hv
    have hrv : r∈v.edges := (Finset.mem_filter.mp hvr).2.2
    refine ⟨hrv,?_⟩
    rcases Finset.mem_insert.mp hf with rfl|hfu
    · exact hfv
    · exact (hne (offer_eq_of_two_edges (Ne.symm hfr) hrv hfv
        ((mem_offerEdges u _).mp hr) ((mem_offerEdges u _).mp hfu))).elim
  apply Finset.card_le_one_iff.mpr
  intro v w hv hw
  have hro : r≠old := fun h => ho (h ▸ hr)
  exact offer_eq_of_two_edges hro (hprove v hv).1 (hprove v hv).2
    (hprove w hw).1 (hprove w hw).2

/-- Every ordinary appended triangle adds exactly two tested resources. -/
theorem strictArm_third_ordinary_card_six (u v : Offer) (r old : Edge)
    (hr : r∈offerEdges u) (ho : old∉offerEdges u) (hrv : r∈v.edges)
    (havoid : ∀ f∈insert old (offerEdges u), f≠r → f∉v.edges) :
    ((insert old (offerEdges u)) ∪ offerEdges v).card=6 := by
  classical
  have hi : (insert old (offerEdges u)) ∩ offerEdges v = {r} := by
    ext f
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hf,hv⟩
      by_contra hn
      exact havoid f hf hn ((mem_offerEdges v _).mp hv)
    · rintro rfl
      exact ⟨Finset.mem_insert_of_mem hr,(mem_offerEdges v _).mpr hrv⟩
  have h := Finset.card_union_add_card_inter (insert old (offerEdges u)) (offerEdges v)
  rw [hi,Finset.card_singleton,Finset.card_insert_of_notMem ho,card_offerEdges,card_offerEdges] at h
  omega


/-- Candidate third triangles through the marked new edge, off the shared
completion and avoiding all other currently tested resources. -/
noncomputable def ordinaryThirdArm (T : Finset Offer) (g : Graph)
    (u : Offer) (r old : Edge) : Finset Offer :=
  ((trackingWedges T g r).erase u).filter (fun v =>
    ∀ f∈insert old (offerEdges u), f≠r → f∉v.edges)

theorem ordinaryThirdArm_defect_le_two (T : Finset Offer) (g : Graph)
    (u : Offer) (r old : Edge) (hr : r∈offerEdges u) (ho : old∉offerEdges u) :
    (ordinaryThirdArm T g u r old).card ≤ (trackingWedges T g r).card ∧
    (trackingWedges T g r).card ≤ (ordinaryThirdArm T g u r old).card+2 := by
  classical
  let A := trackingWedges T g r
  let B := A.erase u
  let p (v : Offer) := ∀ f∈insert old (offerEdges u), f≠r → f∉v.edges
  change (B.filter p).card ≤ A.card ∧ A.card ≤ (B.filter p).card+2
  constructor
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (Finset.erase_subset _ _))
  have hpart := Finset.card_filter_add_card_filter_not (s:=B) p
  have hbad : (B.filter fun v => ¬p v).card≤1 := by
    refine (Finset.card_le_card ?_).trans (strictArm_third_exceptional_le_one T g u r old hr ho)
    intro v hv
    obtain ⟨hv,hvp⟩ := Finset.mem_filter.mp hv
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_filter.mpr ⟨hA,hne,?_⟩
    change ¬ (∀ f∈insert old (offerEdges u), f≠r → f∉v.edges) at hvp
    push Not at hvp
    exact hvp
  have hc : A.card≤B.card+1 := by
    by_cases h : u∈A
    · exact le_of_eq (Finset.card_erase_add_one h).symm
    · change A.card≤(A.erase u).card+1
      rw [Finset.erase_eq_of_notMem h]
      omega
  omega


noncomputable def sixArmThirdChoices (T : Finset Offer) (g : Graph) (e : Edge)
    (tu : Offer × Offer) (r : Edge) : Finset Offer :=
  ((trackingWedges T g r).erase tu.2).filter (fun v =>
    ∀ f∈armWitnessEdges e tu, f≠r → f∉v.edges)

/-- Difference between the signed new-role contribution and the centered
six-edge count is between zero and four times the actual four-edge count.
No estimate on the ordinary six-edge count itself is assumed. -/
theorem strictArm_new_role_six_defect (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge→Offer→Edge)
    (harms : ∀ t, arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t) (c : ℝ) :
    let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g;
    let newSigned := ∑ tu ∈ W, ∑ r ∈ newArmEdges arm e tu,
      (((trackingWedges T g r).card:ℝ)-c);
    let six := ∑ tu ∈ W, ∑ r ∈ newArmEdges arm e tu,
      ((sixArmThirdChoices T g e tu r).card:ℝ);
    0 ≤ newSigned-(six-2*c*(W.card:ℝ)) ∧
      newSigned-(six-2*c*(W.card:ℝ)) ≤ 4*(W.card:ℝ) := by
  classical
  let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g
  let b (tu : Offer×Offer) (r : Edge) := ((trackingWedges T g r).card:ℝ) -
    ((sixArmThirdChoices T g e tu r).card:ℝ)
  have hdata (tu : Offer×Offer) (htu : tu∈W) :
      ∃ old : Edge, old ∉ offerEdges tu.2 ∧
      armWitnessEdges e tu = insert old (offerEdges tu.2) ∧
      (newArmEdges arm e tu).card=2 := by
    change tu ∈ liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g at htu
    rw [strictArmWitness_eq_offdiag,liveRootedExtensions_arm_eq] at htu
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp htu
    obtain ⟨ht,ha⟩ := Finset.mem_filter.mp ht
    have he := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2.1
    obtain ⟨old,hnot,hey⟩ := strictArm_resources_one_old_edge e tu.1 tu.2 arm he (harms tu.1) ha hd
    exact ⟨old,hnot,hey,(strictArm_roles_partition e tu.1 tu.2 arm he (harms tu.1) ha hd).2.2⟩
  have hpoint (tu : Offer×Offer) (htu : tu∈W) (r : Edge) (hr : r∈newArmEdges arm e tu) :
      0 ≤ b tu r ∧ b tu r≤2 := by
    obtain ⟨old,ho,hey,_⟩ := hdata tu htu
    have hr' : r∈offerEdges tu.2 := (Finset.mem_erase.mp hr).2
    have h := ordinaryThirdArm_defect_le_two T g tu.2 r old hr' ho
    have heq : sixArmThirdChoices T g e tu r=ordinaryThirdArm T g tu.2 r old := by
      unfold sixArmThirdChoices ordinaryThirdArm
      rw [hey]
    have h₁ : ((sixArmThirdChoices T g e tu r).card:ℝ) ≤ ((trackingWedges T g r).card:ℝ) := by
      rw [heq]
      exact_mod_cast h.1
    have h₂ : ((trackingWedges T g r).card:ℝ) ≤ ((sixArmThirdChoices T g e tu r).card:ℝ)+2 := by
      rw [heq]
      exact_mod_cast h.2
    exact ⟨sub_nonneg.mpr h₁,sub_le_iff_le_add.mpr (by linarith only [h₂])⟩
  let N := ∑ tu ∈ W, ∑ r ∈ newArmEdges arm e tu, (((trackingWedges T g r).card:ℝ)-c)
  let S := ∑ tu ∈ W, ∑ r ∈ newArmEdges arm e tu, ((sixArmThirdChoices T g e tu r).card:ℝ)
  have he : N-(S-2*c*(W.card:ℝ)) = ∑ tu ∈ W, ∑ r ∈ newArmEdges arm e tu, b tu r := by
    have hc : (∑ tu ∈ W, ∑ _r ∈ newArmEdges arm e tu, c)=2*c*(W.card:ℝ) := by
      calc
        _ = ∑ _tu ∈ W, (2:ℝ)*c := by
          apply Finset.sum_congr rfl
          intro tu htu
          obtain ⟨_,_,_,hh⟩ := hdata tu htu
          rw [Finset.sum_const,nsmul_eq_mul,hh]
          norm_num
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    dsimp [N,b,S]
    simp only [Finset.sum_sub_distrib]
    rw [hc]
    ring
  change 0 ≤ N-(S-2*c*(W.card:ℝ)) ∧ N-(S-2*c*(W.card:ℝ)) ≤ _
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun tu htu => Finset.sum_nonneg fun r hr => (hpoint tu htu r hr).1
  calc
    _ ≤ ∑ tu ∈ W, ∑ _r ∈ newArmEdges arm e tu, (2:ℝ) :=
      Finset.sum_le_sum fun tu htu => Finset.sum_le_sum fun r hr => (hpoint tu htu r hr).2
    _ = ∑ _tu ∈ W, (4:ℝ) := by
      apply Finset.sum_congr rfl
      intro tu htu
      obtain ⟨_,_,_,h⟩ := hdata tu htu
      rw [Finset.sum_const,nsmul_eq_mul,h]
      norm_num
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end JSP960.RemovalTerminalLaw
