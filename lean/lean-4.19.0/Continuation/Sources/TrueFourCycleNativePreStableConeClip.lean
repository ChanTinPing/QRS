module

public import TrueFourCycleNativePreStableConeMismatch
public import TrueFourCycleNativeConeReverseLabels
@[expose] public section

/-! Freeze the complement of each short prefix in a single cone's
effective tape. These two prefix coordinate sets are disjoint before
any common-depth stabilization of the outside scanners. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def nativeLeftConePrefixKeys (ban : Finset Offer)
    (r : Call Root g os B) (τ : Fin L→OfferType os) (d : ℕ) :
    Set (EffectiveScopedBase g os B ban) :=
  {k | match k with
    | .inl U => ∃ j : Fin L, j.val < d ∧ τ j = U
    | .inr (e, _) => ∃ i < d, e ∈ (leftNamedConeCall r τ i).focus}

def clippedNativePrefixTape {K : Type*} (A : Set K) (x : K→ℝ) : K→ℝ := by
  classical
  exact fun j=>if j∈A then x j else 2

theorem clipped_native_prefix_clock_agrees {K : Type*} (A : Set K) (x : K→ℝ) {i : K} (hi : i∈A) :
    clippedNativePrefixTape A x i=x i := by
  classical
  simp [clippedNativePrefixTape,hi]

private theorem reverse_cone_rim_exact {J : ℕ} (xs : Fin (J+1)↪ℕ) (i : Fin J) :
    coneRim (reverseConeLabels xs) i=coneRim xs i.rev := by
  simp [coneRim,Fin.rev_castSucc,Fin.rev_succ,edge_comm]

theorem reversed_forward_frontier_eq_backward
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (i : Fin (L+1)) :
    coneForwardReach v (reverseConeLabels xs) i=coneBackwardReach v xs i.rev := by
  classical
  ext e
  simp only [coneForwardReach,coneBackwardReach,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
    Finset.mem_filter,Finset.mem_univ,true_and,coneSpoke,reverse_cone_labels_apply,reverse_cone_rim_exact]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨j.rev,?_,he⟩
    have hai := i.isLt
    have haj := j.isLt
    simp only [Fin.val_rev]
    omega
  · rintro ⟨j,hj,he⟩
    refine ⟨j.rev,?_,?_⟩
    · have hai := i.isLt
      have haj := j.isLt
      simp only [Fin.val_rev] at hj ⊢
      omega
    · simpa using he

set_option maxHeartbeats 6500000 in
theorem true_routed_opposite_prefix_sets_disjoint
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (r s : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hG : (physicalCall s).focus={coneSpoke v xs (Fin.last L)})
    (hP : r.parent=none) (hQ : s.parent=none) (hr : supportedFocus r) (hs : supportedFocus s)
    (d : ℕ) (hD : 2*d≤L) :
    Disjoint (nativeLeftConePrefixKeys ban r τ d)
      (nativeLeftConePrefixKeys ban s (fun j=>τ j.rev) d) := by
  classical
  let ys := reverseConeLabels xs
  let σ := fun j : Fin L=>τ j.rev
  have hY : ∀ i,v≠ys i := fun i=>hV i.rev
  have hσ (j : Fin L) : faceVerts (σ j).val={v,ys j.castSucc,ys j.succ} := by
    rw [show σ j=τ j.rev from rfl,hτ]
    ext e
    simp [ys,Fin.rev_castSucc,Fin.rev_succ,or_comm]
  have hS : (physicalCall s).focus={coneSpoke v ys 0} := by simpa [ys,coneSpoke] using hG
  have hLeft := (left_named_cone_call_port_and_admission hinit v xs hV τ hτ r hF hP hr).1
  have hRight := (left_named_cone_call_port_and_admission hinit v ys hY σ hσ s hS hQ hs).1
  rw [Set.disjoint_left]
  intro k hA hB
  cases k with
  | inl U =>
    obtain ⟨i,hi,hU⟩ := hA
    obtain ⟨j,hj,hU'⟩ := hB
    have he : i=j.rev := coneNamedOffer_injective v xs hV (fun j=>(τ j).val) hτ
      (congrArg Subtype.val (hU.trans hU'.symm))
    have hs := congrArg Fin.val he
    simp only [Fin.val_rev] at hs
    omega
  | inr z =>
    obtain ⟨i,hi,he⟩ := hA
    obtain ⟨j,hj,hf⟩ := hB
    let I : Fin (L+1) := ⟨i,by omega⟩
    let J : Fin (L+1) := ⟨j,by omega⟩
    let P := actualPresentation Root g os B hinit
    have hLeftF := routed_cone_port_focus_eq_frontier P true v xs (fun j=>(τ j).val) (hLeft I).1
    have hRightF := routed_cone_port_focus_eq_frontier P true v ys (fun j=>(σ j).val) (hRight J).1
    have hLi : z.1.val∈coneForwardReach v xs I := by
      have hM : z.1.val∈(P.data (leftNamedConeCall r τ I.val)).focus :=
        (physicalFocus_mem_iff (leftNamedConeCall r τ I.val) z.1).mpr he
      rw [hLeftF] at hM
      exact hM
    have hRj : z.1.val∈coneBackwardReach v xs J.rev := by
      rw [←reversed_forward_frontier_eq_backward]
      have hM : z.1.val∈(P.data (leftNamedConeCall s σ J.val)).focus :=
        (physicalFocus_mem_iff (leftNamedConeCall s σ J.val) z.1).mpr hf
      rw [hRightF] at hM
      exact hM
    have hh := opposite_named_frontiers_meet_at_same_spoke_or_rim v xs hV I J.rev hLi hRj
    rcases hh with ⟨h,_⟩|⟨k,ha,hb,_⟩
    · simp [I,J,Fin.val_rev] at h
      omega
    · simp [I,J,Fin.val_rev] at ha hb
      omega

set_option maxHeartbeats 6000000 in
theorem actual_left_clipped_root_mismatch_forces_decreasing_named
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (x : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (q d : ℕ) (hDL : d≤L) (hDQ : d≤q) (s : ℝ) :
    let y := clippedNativePrefixTape (nativeLeftConePrefixKeys ban r τ d) x
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (timed (x∘key) cat nxt q (.inl r) s).2≠(timed (y∘key) cat nxt q (.inl r) s).2 →
    ∀ i : Fin d, x (.inl (τ ⟨i.val,i.isLt.trans_le hDL⟩)) <
      (if i.val=0 then s else
        x (.inl (τ ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) (i.isLt.trans_le hDL)⟩))) := by
  intro y key cat nxt hDiff
  exact actual_left_cone_shallow_named_difference_forces_ordered_prefix hinit ban x y v xs hV τ hτ
    hBan r hF hP hSup q d hDL hDQ s
    (fun j hj=>(clipped_native_prefix_clock_agrees (nativeLeftConePrefixKeys ban r τ d)
      x (i:=.inl (τ j)) (by
        change ∃ k : Fin L,k.val<d ∧ τ k=τ j
        exact ⟨j,hj,rfl⟩)).symm)
    (fun i hi e he a=>(clipped_native_prefix_clock_agrees (nativeLeftConePrefixKeys ban r τ d)
      x (i:=.inr (e,a)) (by
        change ∃ k<d,e∈(leftNamedConeCall r τ k).focus
        exact ⟨i,hi,he⟩)).symm)
    hDiff

end
end JSP960.TrueFourCycle
