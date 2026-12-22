module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkCleanSeam
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_root_distinct_head_types_no_shared
    (V W : DegreeGateWord) (h : V.head?.map Prod.fst ≠ W.head?.map Prod.fst) :
    ∀ i,¬DegreeGateSharedIndex V W i := by
  intro i
  rintro ⟨hV,hW,hEq⟩
  cases V with
  | nil => simp at hV
  | cons v V =>
    cases W with
    | nil => simp at hW
    | cons w W =>
      apply h
      cases i with
      | zero =>
        have he := congrArg Prod.snd hEq
        simpa [degreeGateAncestorAt] using congrArg some he
      | succ i =>
        have he := congrArg (fun z : DegreeGateWordOffer => z.1.head?.map Prod.fst) hEq
        simpa [degreeGateAncestorAt] using he

/-- Full raw graft at the original root. The common marked offer is
built on the closing edge; both parent omissions and the literal
zero shared index are proved from the clean joined walk. -/
theorem off_native_true_root_clean_walk_raw_graft
    (N d : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x s y z : ℕ) (A B : List ℕ)
    (hND : (s::A++B).Nodup) (hx : x∉s::A++B) (hMin : 2≤A.length+B.length)
    (hy : (s::A).getLast?=some y) (hz : (s::B).getLast?=some z) (hyz : y≠z)
    (hStars : (s::A++B).toFinset.image (edge x)⊆G.toFinset)
    (hRim : offShortAliasRimPathEdges (offShortRootForkRim s A B)⊆G.toFinset)
    (hSeam : edge y z∈G.toFinset)
    (hLd : A.length<d) (hRd : B.length<d) :
    ∃ (V W : DegreeGateWord) (τ : Offer),
      OffShortAliasRimTrace x s A V ∧ OffShortAliasRimTrace x s B W ∧
      faceVerts τ={x,y,z} ∧ offShortTrueNonnested τ V W ∧
      (edge x s,(V,W),τ)∈degreeGateNativeMarkedSector N d A.length B.length 0 G := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  have hND' := List.nodup_cons.mp hND
  have hNDA : (s::A).Nodup := List.nodup_cons.mpr
    ⟨fun h=>hND'.1 (List.mem_append_left _ h),(List.nodup_append'.mp hND'.2).1⟩
  have hNDB : (s::B).Nodup := List.nodup_cons.mpr
    ⟨fun h=>hND'.1 (List.mem_append_right _ h),(List.nodup_append'.mp hND'.2).2.1⟩
  have hIncludeA : ∀ r∈s::A,r∈s::A++B := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hr)
  have hIncludeB : ∀ r∈s::B,r∈s::A++B := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)
  have hStarA : (s::A).toFinset.image (edge x)⊆G.toFinset := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact hStars (mem_image_of_mem _ (List.mem_toFinset.mpr (hIncludeA u (List.mem_toFinset.mp hu))))
  have hStarB : (s::B).toFinset.image (edge x)⊆G.toFinset := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact hStars (mem_image_of_mem _ (List.mem_toFinset.mpr (hIncludeB u (List.mem_toFinset.mp hu))))
  rw [off_short_true_root_fork_rim_path] at hRim
  obtain ⟨V,hV,hAllowedV,hLV,hEndV,hSpV⟩ := off_native_actual_clean_link_arm_graft N G hG x s A none
    hNDA (fun h=>hx (hIncludeA _ h)) (fun r hr=>hRim (mem_union_left _ hr)) hStarA (by simp)
  obtain ⟨W,hW,hAllowedW,hLW,hEndW,hSpW⟩ := off_native_actual_clean_link_arm_graft N G hG x s B none
    hNDB (fun h=>hx (hIncludeB _ h)) (fun r hr=>hRim (mem_union_right _ hr)) hStarB (by simp)
  have hLastMem {L : List ℕ} {v : ℕ} (h : L.getLast?=some v) : v∈L := by
    obtain ⟨_,hV⟩ := List.mem_getLast?_eq_getLast (show v∈L.getLast? by simp [h])
    rw [hV]; exact List.getLast_mem _
  have hY : y∈s::A := hLastMem hy
  have hZ : z∈s::B := hLastMem hz
  have hxy : x≠y := fun h=>hx (h ▸ hIncludeA _ hY)
  have hxz : x≠z := fun h=>hx (h ▸ hIncludeB _ hZ)
  obtain ⟨τ,⟨hτ,hFace⟩,_⟩ := off_native_link_three_live_offer N G hG x y z hxy hxz hyz
    (hStarA (mem_image_of_mem _ (List.mem_toFinset.mpr hY)))
    (hStarB (mem_image_of_mem _ (List.mem_toFinset.mpr hZ))) hSeam
  obtain ⟨hSeamA,hSeamB⟩ := off_native_true_root_clean_seam_absent s y z A B hND hMin hy hz
  obtain ⟨hNoV,hLastV⟩ := off_native_clean_root_seam_omits_mark x y z V _ τ hFace hxy.symm hxz.symm hSeamA hSpV
  obtain ⟨hNoW,hLastW⟩ := off_native_clean_root_seam_omits_mark x y z W _ τ hFace hxy.symm hxz.symm hSeamB hSpW
  have he₁ : edge x y∈τ.edges := by
    apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxy⟩) <;> rw [hFace] <;> simp
  have he₂ : edge x z∈τ.edges := by
    apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxz⟩) <;> rw [hFace] <;> simp
  have hDirectV : (V,τ)∈degreeGateDirectRoster T d (edge x s) none :=
    (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr ⟨hAllowedV,by rwa [hLV],hτ,hLastV,hEndV _ hy ▸ he₁⟩
  have hDirectW : (W,τ)∈degreeGateDirectRoster T d (edge x s) none :=
    (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr ⟨hAllowedW,by rwa [hLW],hτ,hLastW,hEndW _ hz ▸ he₂⟩
  have hHeads : V.head?.map Prod.fst≠W.head?.map Prod.fst := by
    intro h
    cases V with
    | nil =>
      have hW0 : W=[] := by cases W <;> simp_all
      simp [hW0] at hLV hLW
      omega
    | cons v V =>
      cases W with
      | nil => simp at h
      | cons w W =>
        cases A with
        | nil => simp at hLV
        | cons a A =>
          cases B with
          | nil => simp at hLW
          | cons b B =>
            have hvw : v.1=w.1 := by simpa using h
            have hf : ({x,s,a}:Finset ℕ)={x,s,b} := hV.1.symm.trans
              ((congrArg faceVerts hvw).trans hW.1)
            have ha : a∉({x,s,b}:Finset ℕ) := by
              have haX : a≠x := fun h=>hx (h ▸ List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
              have haS : a≠s := fun h=>hND'.1 (h ▸ List.mem_append_left _ List.mem_cons_self)
              have haB : a≠b := (List.disjoint_iff_ne.mp (List.nodup_append'.mp hND'.2).2.2) _ List.mem_cons_self _ List.mem_cons_self
              simp [haX,haS,haB]
            exact ha (hf ▸ (by simp : a∈({x,s,a}:Finset ℕ)))
  have hCut : ∀ i,DegreeGateSharedIndex V W i↔i<0 := by
    intro i
    exact ⟨fun h=>False.elim (off_native_root_distinct_head_types_no_shared V W hHeads i h),
      fun h=>False.elim (Nat.not_lt_zero _ h)⟩
  have hNoCone (P Q : DegreeGateWord)
      (hPQ : P.head?.map Prod.fst ≠ Q.head?.map Prod.fst)
      (hNoQ : ∀ w∈Q,w.1≠τ) : ¬DegreeGateClockCone (P,τ) (Q,τ) := by
    intro h
    rcases h with he | ⟨e,R,hEq⟩
    · exact hPQ (congrArg (fun j : DegreeGateWordOffer => j.1.head?.map Prod.fst) he)
    · change (P++[(τ,e)])++R=Q at hEq
      have hm : (τ,e)∈Q := by
        rw [←hEq]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      exact hNoQ (τ,e) hm rfl
  have hNonnested : offShortTrueNonnested τ V W :=
    ⟨hNoCone V W hHeads hNoW,hNoCone W V hHeads.symm hNoV⟩
  refine ⟨V,W,τ,hV,hW,hFace,hNonnested,?_⟩
  have hRoot := hStars (mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_cons_self : s∈s::A++B)))
  apply mem_biUnion.mpr
  refine ⟨edge x s,mem_filter.mpr ⟨?_,List.mem_toFinset.mp hRoot⟩,?_⟩
  · exact List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp hRoot))
  · exact mem_image.mpr ⟨((V,τ),(W,τ)),mem_filter.mpr
      ⟨mem_product.mpr ⟨hDirectV,hDirectW⟩,
        fun h=>hHeads (congrArg (fun j : DegreeGateWord×Offer=>j.1.head?.map Prod.fst) h),
        rfl,hLV,hLW,hCut⟩,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
