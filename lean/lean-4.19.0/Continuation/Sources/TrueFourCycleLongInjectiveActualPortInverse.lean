module

public import TrueFourCycleLongInjectiveRawLocalFootprint
public import TrueFourCycleLongInjectiveActualLocalPort
public import TrueFourCycleLongInjectiveNativeMiddleCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_child_sorted (t : Offer) (e : Edge) (h : e∈t.edges) :
    e.1<e.2 := by
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  exacts [t.ab,t.bc,t.ab.trans t.bc]

theorem longInjective_sorted_spoke_other (e : Edge) (u : ℕ)
    (hSort : e.1<e.2) (hU : endpointOf e u) :
    ∃ x,x≠u ∧ e=edge u x := by
  rcases hU with h|h
  · exact ⟨e.2,(h.symm ▸ hSort.ne.symm),by rw [←h,edge_of_le hSort.le]⟩
  · exact ⟨e.1,(h.symm ▸ hSort.ne),by rw [←h,edge_comm,edge_of_le hSort.le]⟩

theorem longInjective_marked_face_labels {u x y : ℕ} {τ : Offer}
    (hL : edge u x∈τ.edges) (hR : edge u y∈τ.edges) (hxy : x≠y) :
    faceVerts τ={u,x,y} := by
  have hux : u≠x := by
    intro h
    subst x
    have H := longInjective_child_sorted τ _ hL
    simp [edge] at H
  have huy : u≠y := by
    intro h
    subst y
    have H := longInjective_child_sorted τ _ hR
    simp [edge] at H
  have get (v w : ℕ) (h : edge v w∈τ.edges) :
      v∈faceVerts τ ∧ w∈faceVerts τ := by
    have H := face_edge_endpoints (mem_faceEdges.mpr h)
    rcases le_total v w with hv|hw
    · rw [edge_of_le hv] at H
      exact H
    · rw [edge_comm v w,edge_of_le hw] at H
      exact ⟨H.2,H.1⟩
  have h₁ := get u x hL
  have h₂ := get u y hR
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    exacts [h₁.1,h₁.2,h₂.2]
  · rw [faceVerts_card]
    simp [hux,huy,hxy]

/-- The inverse local chart: the three physical roles are read back
from both actual original marks, including the uniquely forced anchor.
No root-fork case is used. -/
theorem longInjective_actual_clean_port_inverse
    (N d a b : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortCleanLocalPorts N d a b G) (hLong : 2≤a+b) :
    ∃ (t : Offer) (u x y : ℕ) (as bs : List ℕ) (A B : DegreeGateWord),
      z.2.1.1=(t,edge u x)::A ∧ z.2.1.2=(t,edge u y)::B ∧
      u∈faceVerts t ∧ x∈faceVerts t ∧ y∈faceVerts t ∧
      as.length=a ∧ bs.length=b ∧
      longInjectiveProtectedArms (faceVerts t) as bs ∧
      longInjectiveArmRead u x as A ∧ longInjectiveArmRead u y bs B ∧
      faceVerts z.2.2={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs} := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨hZ,hCard,_,_⟩ := mem_filter.mp hz
  obtain ⟨hL,hR,hWL,hVL,hCut⟩ := longInjective_native_sector_unpack N d _ _ _ G z hZ
  have hCommon : DegreeGateSharedIndex z.2.1.1 z.2.1.2 0 := (hCut 0).mpr (by norm_num)
  obtain ⟨P,t,l,r,A,B,hP,hWL',hVL'⟩ :=
    longInjective_last_common_raw_step z.2.1.1 z.2.1.2 0 hCommon
  have hPN : P=[] := List.length_eq_zero_iff.mp hP
  subst P
  simp only [List.nil_append] at hWL' hVL'
  have hL' := (degree_gate_direct_roster_spec T d _ _ _ _).mp hL
  have hR' := (degree_gate_direct_roster_spec T d _ _ _ _).mp hR
  rw [hWL'] at hL' hWL hCard
  rw [hVL'] at hR' hVL hCard
  obtain ⟨hT,hp,he,hl,hne,hA⟩ := hL'.1
  obtain ⟨_,_,_,hr,_,hB⟩ := hR'.1
  have ha : A.length=a := by simp only [List.length_cons] at hWL; omega
  have hb : B.length=b := by simp only [List.length_cons] at hVL; omega
  have hSafe0 : longInjectiveProtectedArms (faceVerts t)
      (longInjectiveRawBirths l A) (longInjectiveRawBirths r B) :=
    longInjective_raw_local_protected T z.1 l r t A B he hl hr hA hB (by rwa [ha,hb])
  have hEndL : degreeGateWordEnd l A∈z.2.2.edges := by
    rw [←show degreeGateWordEnd z.1 ((t,l)::A)=degreeGateWordEnd l A from
      degree_gate_word_end_append z.1 [(t,l)] A]
    exact hL'.2.2.2.2
  have hEndR : degreeGateWordEnd r B∈z.2.2.edges := by
    rw [←show degreeGateWordEnd z.1 ((t,r)::B)=degreeGateWordEnd r B from
      degree_gate_word_end_append z.1 [(t,r)] B]
    exact hR'.2.2.2.2
  have hSome : A≠[]∨B≠[] := by
    by_contra H
    push_neg at H
    have ha₀ : a=0 := by simpa [H.1] using ha.symm
    have hb₀ : b=0 := by simpa [H.2] using hb.symm
    omega
  obtain ⟨u,⟨hEL,hER,hUL,hUR,hNoL,hNoR⟩,hUnique⟩ :=
    longInjective_raw_shared_anchor T l r (some t) (some t) A B z.2.2 (faceVerts t) hA hB hEndL hEndR
      (longInjective_anchor_is_initial_face l t hl) (longInjective_anchor_is_initial_face r t hr) hSafe0 hSome
  obtain ⟨x,hx,hxEq⟩ := longInjective_sorted_spoke_other l u (longInjective_child_sorted t l hl) hUL
  obtain ⟨y,hy,hyEq⟩ := longInjective_sorted_spoke_other r u (longInjective_child_sorted t r hr) hUR
  subst l
  subst r
  let as := longInjectiveRawBirths (edge u x) A
  let bs := longInjectiveRawBirths (edge u y) B
  have hRA := longInjective_actual_arm_read_of_old_endpoint T A u x (some t) hA hEL hNoL
  have hRB := longInjective_actual_arm_read_of_old_endpoint T B u y (some t) hB hER hNoR
  rw [longInjective_arm_cursor u x as A hRA] at hEndL
  rw [longInjective_arm_cursor u y bs B hRB] at hEndR
  have hEndNe : longInjectiveArmEnd x as≠longInjectiveArmEnd y bs := by
    intro hEq
    have hInL := longInjective_word_end_endpoint_support T A (edge u x) (some t) hA
      (longInjectiveArmEnd x as) (by
        rw [longInjective_arm_cursor u x as A hRA]
        exact (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inr rfl))
    have hInR := longInjective_word_end_endpoint_support T B (edge u y) (some t) hB
      (longInjectiveArmEnd y bs) (by
        rw [longInjective_arm_cursor u y bs B hRB]
        exact (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inr rfl))
    -- A nonempty arm's end label is an enrolled birth. It cannot
    -- equal the other arm's end, whether that end is old or new.
    rcases hSome with hA'|hB'
    · have has : as≠[] := by
        intro H
        have hLen := congrArg List.length H
        apply hA'
        exact List.length_eq_zero_iff.mp (by simpa [as,longInjectiveRawBirths] using hLen)
      have hm := longInjective_arm_end_mem_tail x as has
      rw [←hEq] at hInR
      rcases hInR with h|h
      · exact hSafe0.2.2.1 _ hm (longInjective_anchor_is_initial_face _ t hr _ h)
      · exact List.disjoint_left.mp hSafe0.2.2.2.2 hm h
    · have hbs : bs≠[] := by
        intro H
        have hLen := congrArg List.length H
        apply hB'
        exact List.length_eq_zero_iff.mp (by simpa [bs,longInjectiveRawBirths] using hLen)
      have hm := longInjective_arm_end_mem_tail y bs hbs
      rw [hEq] at hInL
      rcases hInL with h|h
      · exact hSafe0.2.2.2.1 _ hm (longInjective_anchor_is_initial_face _ t hl _ h)
      · exact List.disjoint_left.mp hSafe0.2.2.2.2 h hm
  exact ⟨t,u,x,y,as,bs,A,B,hWL',hVL',
    longInjective_anchor_is_initial_face _ t hl _ ((longInjective_endpoint_edge_iff _ _ _).mpr (Or.inl rfl)),
    longInjective_anchor_is_initial_face _ t hl _ ((longInjective_endpoint_edge_iff _ _ _).mpr (Or.inr rfl)),
    longInjective_anchor_is_initial_face _ t hr _ ((longInjective_endpoint_edge_iff _ _ _).mpr (Or.inr rfl)),
    by simpa [as,longInjectiveRawBirths] using ha,by simpa [bs,longInjectiveRawBirths] using hb,
    hSafe0,hRA,hRB,longInjective_marked_face_labels hEndL hEndR hEndNe⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
