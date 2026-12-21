module

public import BookPrivateCavitySameMStaticNearPaths
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_last_mem (N : V→Finset V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom N k x w) (a : V) : w.getLastD a∈w := by
  induction h generalizing a with
  | zero => simp [List.getLastD_cons]
  | next _ _ ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (ih _)

omit [DecidableEq V] in
theorem xorWalk_last_tip (A : V→V→Bool) (u v : V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom (xorNeighborhood A u v) k x w) (hx : xorTip A u v x) (a : V) :
    xorTip A u v (w.getLastD a) := by
  induction h generalizing a with
  | zero => exact hx
  | next hxy _ ih =>
    rw [List.getLastD_cons]
    exact ih ((xor_neighborhood_mem A u v _ _).mp hxy).2.1 _

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_endpoints_ne (N : V→Finset V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom N (k+1) x w) (hs : w.Nodup) (a : V) : x≠w.getLastD a := by
  cases h with
  | next hxy hw =>
    rw [List.getLastD_cons]
    intro he
    exact (List.nodup_cons.mp hs).1 (he ▸ hostWalk_last_mem N k _ _ hw x)

omit [DecidableEq V] in
theorem xorWalk_sameComponent (A : V→V→Bool) (u v : V) (comp : V→V)
    (hComp : ∀x y,y∈xorNeighborhood A u v x→comp x=comp y)
    (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom (xorNeighborhood A u v) k x w) (a : V) : comp x=comp (w.getLastD a) := by
  induction h generalizing a with
  | zero => rfl
  | next hxy _ ih =>
    rw [List.getLastD_cons]
    exact (hComp _ _ hxy).trans (ih _)

noncomputable def withinTipPairs (A : V→V→Bool) (u v : V) (comp : V→V) : Finset (V×V) :=
  Finset.univ.filter (fun xy => distinctCycle u v xy.1 xy.2 ∧ xorTip A u v xy.1 ∧ xorTip A u v xy.2 ∧
    comp xy.1=comp xy.2)

noncomputable def crossTipPairs (A : V→V→Bool) (u v : V) (comp : V→V) : Finset (V×V) :=
  Finset.univ.filter (fun xy => distinctCycle u v xy.1 xy.2 ∧ xorTip A u v xy.1 ∧ xorTip A u v xy.2 ∧
    comp xy.1≠comp xy.2)

theorem xorNearPairs_subset_within (A : V→V→Bool) (u v : V) (r : ℕ) (comp : V→V)
    (hComp : ∀ x y,y∈xorNeighborhood A u v x→comp x=comp y) :
    xorNearPairs A u v r⊆withinTipPairs A u v comp := by
  intro xy hxy
  obtain ⟨⟨k,w⟩,hw,rfl⟩ := Finset.mem_image.mp hxy
  obtain ⟨hK,hw⟩ := Finset.mem_sigma.mp hw
  have hk := (Finset.mem_Icc.mp hK).1
  change 1≤k at hk
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨⟨x,hW⟩,hW'⟩ := (physicalXorPath_mem A u v (k+1) w).mp hw
  have hX := physicalXorPath_start_tip A u v k x w hW
  have hY := xorWalk_last_tip A u v (k+1) x w hW hX v
  have hC := xorWalk_sameComponent A u v comp hComp (k+1) x w hW v
  have hne := hostWalk_endpoints_ne (xorNeighborhood A u v) k x w hW hW' v
  have hUV : u≠v := by intro h; subst v; exact hX.2.2 rfl
  have hD : distinctCycle u v x (w.getLastD v) := ⟨hUV,hX.1.symm,hY.1.symm,hX.2.1.symm,hY.2.1.symm,hne⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    unfold xorEndpoints
    rw [hostWalk_first _ _ _ _ hW u]
    exact ⟨hD,hX,hY,hC⟩⟩

theorem path_near_within_error (A : V→V→Bool) (u v : V) (m : ℝ) (r : ℕ) (comp : V→V)
    (hComp : ∀x y,y∈xorNeighborhood A u v x→comp x=comp y) :
    |(∑ z∈withinTipPairs A u v comp,globalTipWeight A u v m z) -
     ∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w| ≤
      nearPairDuplicateMass A u v m r +
      ∑ z∈withinTipPairs A u v comp\xorNearPairs A u v r, |globalTipWeight A u v m z| := by
  let Q := withinTipPairs A u v comp
  let P := xorNearPairs A u v r
  let W := globalTipWeight A u v m
  let T := ∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w
  have hs : P⊆Q := xorNearPairs_subset_within A u v r comp hComp
  have h := physical_near_pair_replacement A u v m r
  have hDiff := Finset.sum_sdiff hs (f:=W)
  change |((∑ z∈Q,W z)-T)|≤nearPairDuplicateMass A u v m r+∑ z∈Q\P,|W z|
  rw [←hDiff]
  calc
    _ = |(∑ z∈P,W z)-T + ∑ z∈Q\P,W z| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h (Finset.abs_sum_le_sum_abs _ _))

theorem fullColor_pair_split (A : V→V→Bool) (m : ℝ) (comp : V→V→V→V) :
    orderedColorKernel (edgeWeight A) (fun u v x y=>tipPairWeight A m u v x y) =
      (∑ u,∑ v,∑ z∈withinTipPairs A u v (comp u v),globalTipWeight A u v m z)+
      (∑ u,∑ v,∑ z∈crossTipPairs A u v (comp u v),globalTipWeight A u v m z) := by
  unfold orderedColorKernel
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold withinTipPairs crossTipPairs
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hd : distinctCycle u v x y
  · by_cases hx : xorTip A u v x
    · by_cases hy : xorTip A u v y
      · by_cases hC : comp u v x=comp u v y <;> simp [hd,hx,hy,hC,globalTipWeight,tipSign]
      · have he : A u y=A v y := by
          have hh := hd
          unfold distinctCycle at hh
          exact Classical.byContradiction (fun h => hy ⟨hh.2.2.1.symm,hh.2.2.2.2.1.symm,h⟩)
        simp [hd,hx,hy,edgeWeight,he]
    · have he : A u x=A v x := by
        have hh := hd
        unfold distinctCycle at hh
        exact Classical.byContradiction (fun h => hx ⟨hh.2.1.symm,hh.2.2.2.1.symm,h⟩)
      simp [hd,hx,edgeWeight,he]
  · simp [hd]

end JSP960.BookPrivateCavity.SameM

