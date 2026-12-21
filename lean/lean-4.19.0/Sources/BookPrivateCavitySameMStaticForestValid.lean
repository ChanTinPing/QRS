module

public import BookPrivateCavitySameMStaticForestCover
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem hostWalk_valid_vertices (N : V→Finset V) (P : V→Prop)
    (hN : ∀ x y,P x→y∈N x→P y) {k : ℕ} {x : V} {w : List V}
    (hW : IsHostWalkFrom N k x w) (hx : P x) : ∀ y∈w,P y := by
  induction hW with
  | zero x => intro y hy; simpa [List.mem_singleton.mp hy] using hx
  | next hxy hw ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact ih (hN _ _ hx hxy) y hy

theorem forestTouched_valid_vertices (N : V→Finset V) (P : V→Prop)
    (hN : ∀ x y,P x→y∈N x→P y) (S : Finset V) (hs : ∀ x∈S,P x)
    (ks : List ℕ) (ps : List (List V)) (hp : ps∈forestAttachmentRoster N ks S) :
    ∀ x∈forestTouched S ps,P x := by
  induction ks generalizing S ps with
  | nil =>
    have he : ps=[] := Finset.mem_singleton.mp hp
    simpa [he,forestTouched] using hs
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨a,ha,hw₀⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hw := (fixedStartHostWalk_spec _ _ _ _).mp hw₀
    apply ih (S∪p.tail.toFinset) _ q hQ
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hs x hx
    · exact hostWalk_valid_vertices N P hN hw (hs a ha) x
        ((List.tail_sublist p).subset (List.mem_toFinset.mp hx))

omit [DecidableEq V] in
theorem hostWalk_mono_pred (N N' : V→Finset V) (hN : ∀ x y,y∈N x→y∈N' x)
    {k : ℕ} {x : V} {w : List V} (hW : IsHostWalkFrom N k x w) :
    IsHostWalkFrom N' k x w := by
  induction hW with
  | zero x => exact .zero x
  | next hxy _ ih => exact .next (hN _ _ hxy) ih

theorem forestAttachmentRoster_mono (N N' : V→Finset V)
    (hN : ∀ x y,y∈N x→y∈N' x) (ks : List ℕ) (S : Finset V) :
    forestAttachmentRoster N ks S⊆forestAttachmentRoster N' ks S := by
  induction ks generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons k ks ih =>
    intro ps h
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨hPW,hRest⟩ := Finset.mem_filter.mp hP
    obtain ⟨a,ha,hw₀⟩ := Finset.mem_biUnion.mp hPW
    have hw := (fixedStartHostWalk_spec _ _ _ _).mp hw₀
    refine Finset.mem_biUnion.mpr ⟨p,?_,Finset.mem_image.mpr ⟨q,ih _ hQ,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,
      (fixedStartHostWalk_spec _ _ _ _).mpr (hostWalk_mono_pred N N' hN hw)⟩,hRest⟩

end JSP960.BookPrivateCavity.SameM
