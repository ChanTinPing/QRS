module

public import BookPrivateCavitySameMReservoirRowGeometry
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def rowChoice (I J : Finset V) (flag : Bool) : Finset V := if flag then I else J

noncomputable def pinnedTwoRowGraph (X : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) :
    V⊕Bool → V⊕Bool → Bool
  | .inl x, .inl y => decide (Sym2.mk (x,y)∈X)
  | .inl x, .inr f => decide (x∈rowChoice I J f)
  | .inr f, .inl x => decide (x∈rowChoice I J f)
  | .inr f, .inr g => if f=g then false else uv

def triangleFreeBool {V : Type*} (G : V→V→Bool) : Prop :=
  ∀ x y z, G x y=true → G x z=true → G y z=true → False

omit [Fintype V] in
theorem pinnedTwoRowGraph_symm (X : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) :
    ∀ x y,pinnedTwoRowGraph X I J uv x y=pinnedTwoRowGraph X I J uv y x := by
  intro x y
  cases x <;> cases y
  · rename_i x y
    simp only [pinnedTwoRowGraph,Sym2.mk_prod_swap_eq (p:=(x,y))]
    exact congrArg (fun e => decide (e∈X)) (Sym2.mk_prod_swap_eq (p:=(x,y))).symm
  · rfl
  · rfl
  · simp [pinnedTwoRowGraph,eq_comm]

theorem exterior_triangle_free_iff (X : Finset (Sym2 V))
    (hX : ∀e∈X,¬e.IsDiag) :
    Compatible physicalTriangleSites id X ↔
      ∀ x y z : V, Sym2.mk (x,y)∈X → Sym2.mk (x,z)∈X → Sym2.mk (y,z)∈X → False := by
  constructor
  · intro h x y z hxy hxz hyz
    have hhxy : x≠y := fun he => hX _ hxy (Sym2.mk_isDiag_iff.mpr he)
    have hhxz : x≠z := fun he => hX _ hxz (Sym2.mk_isDiag_iff.mpr he)
    have hhyz : y≠z := fun he => hX _ hyz (Sym2.mk_isDiag_iff.mpr he)
    exact h (pivotTriangle x y z) ((physicalTriangleSites_mem _).mpr ⟨x,y,z,hhxy,hhxz,hhyz,rfl⟩)
      (Finset.insert_subset hxy (Finset.insert_subset hxz (Finset.singleton_subset_iff.mpr hyz)))
  · intro h C hC hsub
    obtain ⟨x,y,z,_,_,_,rfl⟩ := (physicalTriangleSites_mem C).mp hC
    exact h x y z (hsub (by simp [pivotTriangle])) (hsub (by simp [pivotTriangle,pivotLegs]))
      (hsub (by simp [pivotTriangle,pivotLegs]))

theorem pinned_two_row_triangle_free_iff (X : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (hX : ∀e∈X,¬e.IsDiag) :
    triangleFreeBool (pinnedTwoRowGraph X I J uv) ↔
      Compatible physicalTriangleSites id X ∧
      Disjoint X (pinnedRowForbidden I J) ∧ (uv=true → Disjoint I J) := by
  let G := pinnedTwoRowGraph X I J uv
  constructor
  · intro h
    refine ⟨(exterior_triangle_free_iff X hX).mpr ?_,Finset.disjoint_left.mpr ?_,?_⟩
    · intro x y z hxy hxz hyz
      exact h (.inl x) (.inl y) (.inl z) (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hxz) (by simpa [G,pinnedTwoRowGraph] using hyz)
    · intro e he hF
      refine Sym2.inductionOn e (fun x y he hF => ?_) he hF
      rcases Finset.mem_union.mp hF with hi|hj
      · obtain ⟨hx,hy,_⟩ := (rowForbidden_mk I x y).mp hi
        exact h (.inl x) (.inl y) (.inr true) (by simpa [G,pinnedTwoRowGraph] using he)
          (by simpa [G,pinnedTwoRowGraph,rowChoice] using hx) (by simpa [G,pinnedTwoRowGraph,rowChoice] using hy)
      · obtain ⟨hx,hy,_⟩ := (rowForbidden_mk J x y).mp hj
        exact h (.inl x) (.inl y) (.inr false) (by simpa [G,pinnedTwoRowGraph] using he)
          (by simpa [G,pinnedTwoRowGraph,rowChoice] using hx) (by simpa [G,pinnedTwoRowGraph,rowChoice] using hy)
    · intro huv
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact h (.inl x) (.inr true) (.inr false)
        (by simpa [G,pinnedTwoRowGraph,rowChoice] using hx) (by simpa [G,pinnedTwoRowGraph,rowChoice] using hy)
        (by simpa [G,pinnedTwoRowGraph] using huv)
  · rintro ⟨hComp,hD,hUV⟩
    have hEx := (exterior_triangle_free_iff X hX).mp hComp
    have hOne (x y : V) (f : Bool) (hx : x∈rowChoice I J f)
        (hy : y∈rowChoice I J f) (hxy : Sym2.mk (x,y)∈X) : False := by
      have hne : x≠y := fun he => hX _ hxy (Sym2.mk_isDiag_iff.mpr he)
      have hR : Sym2.mk (x,y)∈pinnedRowForbidden I J := by
        cases f
        · exact Finset.mem_union_right _ ((rowForbidden_mk J x y).mpr ⟨hx,hy,hne⟩)
        · exact Finset.mem_union_left _ ((rowForbidden_mk I x y).mpr ⟨hx,hy,hne⟩)
      exact Finset.disjoint_left.mp hD hxy hR
    have hTwo (x : V) (p q : Bool) (hp : x∈rowChoice I J p) (hq : x∈rowChoice I J q)
        (hpq : G (.inr p) (.inr q)=true) : False := by
      cases p <;> cases q
      · simp [G,pinnedTwoRowGraph] at hpq
      · exact Finset.disjoint_left.mp (hUV (by simpa [G,pinnedTwoRowGraph] using hpq)) hq hp
      · exact Finset.disjoint_left.mp (hUV (by simpa [G,pinnedTwoRowGraph] using hpq)) hp hq
      · simp [G,pinnedTwoRowGraph] at hpq
    intro x y z hxy hxz hyz
    cases x <;> cases y <;> cases z
    · exact hEx _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hxz) (by simpa [G,pinnedTwoRowGraph] using hyz)
    · exact hOne _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxz)
        (by simpa [G,pinnedTwoRowGraph] using hyz) (by simpa [G,pinnedTwoRowGraph] using hxy)
    · exact hOne _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hyz) (by simpa [G,pinnedTwoRowGraph] using hxz)
    · exact hTwo _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hxz) hyz
    · exact hOne _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hxz) (by simpa [G,pinnedTwoRowGraph] using hyz)
    · exact hTwo _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxy)
        (by simpa [G,pinnedTwoRowGraph] using hyz) hxz
    · exact hTwo _ _ _ (by simpa [G,pinnedTwoRowGraph] using hxz)
        (by simpa [G,pinnedTwoRowGraph] using hyz) hxy
    · rename_i p q r
      cases p <;> cases q <;> cases r <;> simp [G,pinnedTwoRowGraph] at hxy hxz hyz

noncomputable def outsideEndpoints (e : Sym2 V) : Finset V := {physicalU e,physicalV e}

def shiftedOutsideTarget (p I J : Finset V) : Finset V := symmDiff p (symmDiff I J)

def twoRowsOkay (F : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) : Prop :=
  Disjoint F (pinnedRowForbidden I J) ∧ (uv=true → Disjoint I J)

noncomputable def rowCompletionRoster (F R : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (m : ℕ) (p : Finset V) : Finset (Finset (Sym2 V)) :=
  (F∪R).powerset.filter (fun X => F⊆X ∧ X.card=m ∧
    triangleFreeBool (pinnedTwoRowGraph X I J uv) ∧
    symmDiff (incidenceBoundary outsideEndpoints X) (symmDiff I J)=p)

theorem rowCompletionRoster_exact (F R : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) (m : ℕ)
    (p : Finset V) (hRows : twoRowsOkay F I J uv) (hNoLoop : ∀e∈F∪R,¬e.IsDiag) :
    rowCompletionRoster F R I J uv m p =
      fixedExteriorFullCompletions physicalTriangleSites outsideEndpoints F
        (rowReservoir R I J) m (shiftedOutsideTarget p I J) := by
  ext X
  constructor
  · intro hx
    obtain ⟨hX,hF,hm,hT,hP⟩ := Finset.mem_filter.mp hx
    have hS := Finset.mem_powerset.mp hX
    obtain ⟨hC,hI,_⟩ := (pinned_two_row_triangle_free_iff X I J uv (fun e he => hNoLoop e (hS he))).mp hT
    have hsub : X⊆F∪rowReservoir R I J := by
      intro e he
      rcases Finset.mem_union.mp (hS he) with hF|hR
      · exact Finset.mem_union_left _ hF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hR,fun hn => Finset.disjoint_left.mp hI he hn⟩)
    have hp' : incidenceBoundary outsideEndpoints X = shiftedOutsideTarget p I J := by
      rw [shiftedOutsideTarget,←hP]
      exact (symmDiff_left_involutive _ _).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hF,hC,hm,hp'⟩
  · intro hx
    obtain ⟨hX,hF,hC,hm,hP⟩ := Finset.mem_filter.mp hx
    have hS := Finset.mem_powerset.mp hX
    have hR : X⊆F∪R := hS.trans (Finset.union_subset_union_right (rowReservoir_subset R I J))
    have hDis : Disjoint X (pinnedRowForbidden I J) := by
      apply Finset.disjoint_left.mpr
      intro e he hB
      rcases Finset.mem_union.mp (hS he) with hF|hR'
      · exact Finset.disjoint_left.mp hRows.1 hF hB
      · exact (Finset.mem_sdiff.mp hR').2 hB
    have hP' : symmDiff (incidenceBoundary outsideEndpoints X) (symmDiff I J)=p := by
      rw [hP,shiftedOutsideTarget]
      exact symmDiff_left_involutive _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR,hF,hm,
      (pinned_two_row_triangle_free_iff X I J uv (fun e he => hNoLoop e (hR he))).mpr
        ⟨hC,hDis,hRows.2⟩,hP'⟩

omit [Fintype V] in
theorem available_row_restrict (T : Finset (Finset (Sym2 V))) (F R : Finset (Sym2 V)) (I J : Finset V) :
    availablePositions T F (rowReservoir R I J) = rowReservoir (availablePositions T F R) I J := by
  ext e
  simp only [availablePositions,rowReservoir,Finset.mem_sdiff,Finset.mem_filter]
  tauto

omit [Fintype V] in
theorem row_restrict_constraints (T : Finset (Finset (Sym2 V))) (F L H : Finset (Sym2 V))
    (hH : H⊆L) :
    reservoirTriangles T F H = restrictConstraints (reservoirTriangles T F L) (privateEdges F) H := by
  ext k
  constructor
  · intro hk
    obtain ⟨hT,hsub⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT,hsub.trans (Finset.union_subset_union_right hH)⟩,?_⟩
    intro e he
    have hh := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (hsub hh.1)).resolve_left hh.2
  · intro hk
    obtain ⟨hTL,hsub⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hTL).1,?_⟩
    intro e he
    by_cases hF : e∈F
    · exact Finset.mem_union_left _ hF
    · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨he,hF⟩))

theorem rowCompletionRoster_card_kernel (F R : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) (m : ℕ)
    (p : Finset V) (hRows : twoRowsOkay F I J uv) (hNoLoop : ∀e∈F∪R,¬e.IsDiag)
    (hD : Disjoint F R) (hM : F.card≤m) :
    let L := availablePositions physicalTriangleSites F R
    let C := reservoirTriangles physicalTriangleSites F L
    let K := rowReservoir L I J
    (rowCompletionRoster F R I J uv m p).card =
      ((exactRoster K (restrictConstraints C (privateEdges F) K) (privateEdges F) (m-F.card)).filter
        (fun S => incidenceBoundary outsideEndpoints S =
          symmDiff (incidenceBoundary outsideEndpoints F) (shiftedOutsideTarget p I J))).card := by
  dsimp only
  rw [rowCompletionRoster_exact F R I J uv m p hRows hNoLoop,
    fixedExterior_completion_card physicalTriangleSites outsideEndpoints F (rowReservoir R I J) m
      (shiftedOutsideTarget p I J) (hD.mono Finset.Subset.rfl (rowReservoir_subset R I J)) hM]
  unfold fixedExteriorReservoirCompletions
  dsimp only
  rw [available_row_restrict,row_restrict_constraints _ _ _ _ (rowReservoir_subset _ _ _)]

omit [Fintype V] in
theorem card_symmDiff_mod_two (S T : Finset V) :
    (symmDiff S T).card%2=(S.card+T.card)%2 := by
  rw [symmDiff_def]
  change (((S \ T)∪(T \ S)).card)%2=_
  rw [Finset.card_union_of_disjoint]
  · have hS := Finset.card_sdiff_add_card_inter S T
    have hT := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at hT
    omega
  · simp only [Finset.disjoint_left,Finset.mem_sdiff]
    tauto

omit [Fintype V] in
theorem outsideBoundary_even (X : Finset (Sym2 V)) (hX : ∀e∈X,¬e.IsDiag) :
    (incidenceBoundary outsideEndpoints X).card%2=0 := by
  induction X using Finset.induction_on with
  | empty => simp [incidenceBoundary]
  | insert e X he ih =>
    have hN : physicalU e≠physicalV e := by
      intro hh
      have hr : Sym2.mk (physicalU e,physicalV e)=e := physicalEndpoints_spec e
      exact hX e (Finset.mem_insert_self _ _) (hr ▸ Sym2.mk_isDiag_iff.mpr hh)
    have hB := ih (fun a ha => hX a (Finset.mem_insert_of_mem ha))
    unfold incidenceBoundary at hB ⊢
    rw [Finset.fold_insert he,card_symmDiff_mod_two,outsideEndpoints,Finset.card_pair hN]
    omega

omit [Fintype V] in
theorem shifted_row_residue_even (F : Finset (Sym2 V)) (p I J : Finset V)
    (hp : p.card%2=0) (hpar : I.card%2=J.card%2) (hF : ∀e∈F,¬e.IsDiag) :
    (symmDiff (incidenceBoundary outsideEndpoints F) (shiftedOutsideTarget p I J)).card%2=0 := by
  have hb := outsideBoundary_even F hF
  have hI := card_symmDiff_mod_two I J
  have hP := card_symmDiff_mod_two p (symmDiff I J)
  rw [shiftedOutsideTarget,card_symmDiff_mod_two]
  omega

end JSP960.BookPrivateCavity.SameM.Reservoir

