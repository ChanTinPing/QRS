module

public import TrueFourCycleNativeUniqueDeclaredRim
public import TrueFourCycleActualAnchorOffers
@[expose] public section

/-! Existence, not only uniqueness, of an anchored arm in the
actual ordinary registry. Follow the true older parent of the far
endpoint; since the anchor is a seed label it persists at each step.
It is important to use the registry trimmed at the first extra. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

private theorem actual_born_spoke_parent_step
    {m v x : ℕ} (L : BirthLog m)
    (hP : ∀ i,pivotResource L i∈L.ordinary)
    (hv : L.rank v=0) (hx0 : 0<L.rank x) (hx : edge v x∈L.ordinary) :
    ∃ y, L.rank y<L.rank x ∧ edge v y∈L.ordinary ∧ ordinaryAnchorLink L.asEnrollment v y x ∧
      L.resourceParent (edge v x)=some (edge v y) := by
  classical
  have hR : v∈L.backSlots x := by
    rcases L.asEnrollment.ordinaryShape v x hx with hs|hs|hs
    · have H := L.asEnrollment.seedInitial _ hs
      have hX : L.rank x=0 := by
        rcases le_total v x with hvx|hvx
        · rw [edge_of_le hvx] at H
          exact H.2
        · rw [edge_comm,edge_of_le hvx] at H
          exact H.1
      omega
    · exact hs.2
    · have hS : L.rank x<L.rank v := hs.1
      omega
  have hI : ∃ i,L.label i=x := by
    by_cases h : ∃ i,L.label i=x
    · exact h
    · simp [BirthLog.backSlots,h] at hR
  obtain ⟨i,rfl⟩ := hI
  rw [L.backSlots_at_birth,Finset.mem_insert,Finset.mem_singleton] at hR
  obtain ⟨b,hb⟩ : ∃ b : Bool,L.parent i b=v :=
    hR.elim (fun h=>⟨false,h.symm⟩) (fun h=>⟨true,h.symm⟩)
  let y := L.parent i (!b)
  have hy : L.rank y<L.rank (L.label i) := L.older i (!b)
  have hvx : L.label i≠v := by intro h; rw [h,hv] at hx0; omega
  have hyv : y≠v := by
    intro h
    have hB : (!b)=b := L.twoParents i (h.trans hb.symm)
    cases b <;> contradiction
  have hyx : y≠L.label i := by intro h; rw [h] at hy; omega
  have hVy : edge v y∈L.ordinary := by
    have hp := hP i
    cases b
    · simpa only [pivotResource,y,hb,Bool.not_false] using hp
    · simpa only [pivotResource,y,hb,Bool.not_true,edge_comm v] using hp
  have hxy : edge y (L.label i)∈L.ordinary := by
    rw [edge_comm]
    exact bornResource_ordinary L i (!b)
  have hSy : edge y (L.label i)∉L.seed := by
    intro h
    have hR := L.asEnrollment.seedInitial _ h
    have hZ : L.rank (L.label i)=0 := by
      rcases le_total y (L.label i) with hYX|hYX
      · rw [edge_of_le hYX] at hR
        exact hR.2
      · rw [edge_comm,edge_of_le hYX] at hR
        exact hR.1
    omega
  have hPar : L.resourceParent (edge v (L.label i))=some (edge v y) := by
    have h := L.resourceParent_birth i b
    change L.resourceParent (bornResource L i b)=some (pivotResource L i) at h
    rw [bornResource,hb,edge_comm] at h
    cases b
    · simpa only [pivotResource,y,hb,Bool.not_false] using h
    · simpa only [pivotResource,y,hb,Bool.not_true,edge_comm v] using h
  exact ⟨y,hy,hVy,⟨hyv,hvx,hyx,hVy,hx,hxy,hSy⟩,hPar⟩

set_option maxHeartbeats 11000000 in
theorem actual_ordinary_spoke_has_descending_arm
    {m v : ℕ} (L : BirthLog m) (hP : ∀ i,pivotResource L i∈L.ordinary) (hv : L.rank v=0)
    (x : ℕ) (hx : edge v x∈L.ordinary) :
    ∃ (z : ℕ) (l : List ℕ), L.rank z=0 ∧ (x::l).getLast?=some z ∧
      (x::l).Nodup ∧ (x::l).IsChain (fun a b=>ordinaryAnchorLink L.asEnrollment v b a ∧
        L.resourceParent (edge v a)=some (edge v b)) ∧
      (∀ a∈x::l,edge v a∈L.ordinary) ∧ (∀ a∈x::l,L.rank a≤L.rank x) ∧
      l.length≤L.rank x := by
  classical
  induction hn : L.rank x using Nat.strong_induction_on generalizing x with
  | ind e ih =>
    by_cases hz : L.rank x=0
    · exact ⟨x,[],hz,by simp,by simp,by simp,by simpa using hx,by simp [hn],by simp⟩
    · obtain ⟨y,hy,hY,hLink,hPar⟩ := actual_born_spoke_parent_step L hP hv (by omega) hx
      obtain ⟨z,p,hz,hLast,hN,hC,hP',hr,hLon⟩ := ih (L.rank y) (by omega) y hY rfl
      refine ⟨z,y::p,hz,by simpa only [List.getLast?_cons_cons] using hLast,?_,
        List.isChain_cons_cons.mpr ⟨⟨hLink,hPar⟩,hC⟩,?_,?_,by simp only [List.length_cons]; omega⟩
      · refine List.nodup_cons.mpr ⟨?_,hN⟩
        intro hh
        have := hr x hh
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hx
        · exact hP' a ha
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hn.le
        · exact (hr a ha).trans (hn ▸ hy.le)

theorem actual_ordinary_spoke_has_unique_seed_arm
    {m v : ℕ} (L : BirthLog m) (hP : ∀ i,pivotResource L i∈L.ordinary) (hv : L.rank v=0)
    (x : ℕ) (hx : edge v x∈L.ordinary) :
    ∃ (z : ℕ) (A : SeedAnchoredRimArm L.asEnrollment v z x),
      L.rank z=0 ∧ edge v z∈L.seed ∧ A.rest.length≤L.rank x ∧
      ∀ (w : ℕ) (B : SeedAnchoredRimArm L.asEnrollment v w x),L.rank w=0 →
        z::A.rest=w::B.rest := by
  obtain ⟨z,l,hz,hLast,hN,hC,hOrd,_,hLen⟩ := actual_ordinary_spoke_has_descending_arm L hP hv x hx
  have hHead : (x::l).reverse.head?=some z := by rw [List.head?_reverse,hLast]
  obtain ⟨p,hp⟩ := List.head?_eq_some_iff.mp hHead
  let A : SeedAnchoredRimArm L.asEnrollment v z x :=
    ⟨p,hp ▸ List.nodup_reverse.mpr hN,hp ▸ List.isChain_reverse.mpr (hC.imp (fun _ _ h=>h.1)),by
      rw [←hp,List.getLast?_reverse,List.head?_cons]⟩
  have hZ : z∈x::l := by
    rw [←List.mem_reverse]
    rw [hp]
    exact List.mem_cons_self
  have hSeed : edge v z∈L.seed := by
    rcases L.asEnrollment.ordinaryShape v z (hOrd z hZ) with hs|hs|hs
    · exact hs
    · have hS : L.rank v<L.rank z := hs.1
      omega
    · have hS : L.rank z<L.rank v := hs.1
      omega
  have hPay : p.length=l.length := by
    have he := congrArg List.length hp
    simp only [List.length_reverse,List.length_cons] at he
    omega
  exact ⟨z,A,hz,hSeed,hPay ▸ hLen,fun _ B hw=>seed_anchored_rim_arm_unique hv hz hw A B⟩

/-- Every spoke on the actual arm is retained when only the tip
spoke is marked. This can be combined with a stopped-prefix
ancestry-size budget; rank is not a replacement for that budget. -/
theorem actual_ordinary_spoke_arm_uses_only_tip_ancestors
    {m v : ℕ} (L : BirthLog m) (hP : ∀ i,pivotResource L i∈L.ordinary) (hv : L.rank v=0)
    (x : ℕ) (hx : edge v x∈L.ordinary) :
    ∃ (z : ℕ) (A : SeedAnchoredRimArm L.asEnrollment v z x),
      L.rank z=0 ∧ edge v z∈L.seed ∧
      (∀ a∈z::A.rest,edge v a∈L.asResourceForest.retain {edge v x}) ∧
      (z::A.rest).length≤(L.asResourceForest.retain {edge v x}).card := by
  classical
  obtain ⟨z,l,hz,hLast,hN,hChain,hOrd,_,_⟩ := actual_ordinary_spoke_has_descending_arm L hP hv x hx
  let K := L.asResourceForest.retain {edge v x}
  have hTip : edge v x∈K := by
    unfold K ResourceForest.retain
    exact Finset.mem_filter.mpr ⟨L.ordinaryWithin hx,edge v x,Finset.mem_singleton_self _,Relation.ReflTransGen.refl⟩
  have propagate (a : ℕ) (p : List ℕ) (ha : edge v a∈K)
      (h : (a::p).IsChain (fun a b=>ordinaryAnchorLink L.asEnrollment v b a ∧
        L.resourceParent (edge v a)=some (edge v b))) : ∀ b∈a::p,edge v b∈K := by
    induction p generalizing a with
    | nil => simpa using ha
    | cons b p ih =>
      have hBase := (List.isChain_cons_cons.mp h).1
      have hNext : edge v b∈K := L.asResourceForest.retain_closed _ _ ha _ hBase.2
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ha
      · exact ih b hNext (List.isChain_cons_cons.mp h).2 c hc
  have hAll := propagate x l hTip hChain
  have hHead : (x::l).reverse.head?=some z := by rw [List.head?_reverse,hLast]
  obtain ⟨p,hp⟩ := List.head?_eq_some_iff.mp hHead
  let A : SeedAnchoredRimArm L.asEnrollment v z x :=
    ⟨p,hp ▸ List.nodup_reverse.mpr hN,hp ▸ List.isChain_reverse.mpr (hChain.imp (fun _ _ h=>h.1)),by
      rw [←hp,List.getLast?_reverse,List.head?_cons]⟩
  have hZ : z∈x::l := by
    rw [←List.mem_reverse,hp]
    exact List.mem_cons_self
  have hSeed : edge v z∈L.seed := by
    rcases L.asEnrollment.ordinaryShape v z (hOrd z hZ) with hs|hs|hs
    · exact hs
    · have hS : L.rank v<L.rank z := hs.1
      omega
    · have hS : L.rank z<L.rank v := hs.1
      omega
  have hi : Function.Injective (edge v) := by
    intro a b h
    rcases edge_eq_iff.mp h with hh|hh
    · exact hh.2
    · exact hh.2.trans hh.1
  have hR (a : ℕ) (ha : a∈z::p) : edge v a∈K :=
    hAll a (List.mem_reverse.mp (hp.symm ▸ ha))
  refine ⟨z,A,hz,hSeed,hR,?_⟩
  change (z::p).length≤K.card
  rw [←List.toFinset_card_of_nodup A.simple]
  refine Finset.card_le_card_of_injOn (edge v) ?_ hi.injOn
  intro a ha
  exact hR a (List.mem_toFinset.mp ha)

end
end JSP960.TrueFourCycle
