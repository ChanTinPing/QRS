module

public import BookPrivateCavitySameMC4BiasAsymptotic
public import BookPrivateCavitySameMStaticPathRoster
public import BookPrivateCavitySameMReservoirActualPins
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def xorTip (A : V→V→Bool) (u v x : V) : Prop := x≠u ∧ x≠v ∧ A u x≠A v x

noncomputable def xorNeighborhood (A : V→V→Bool) (u v x : V) : Finset V :=
  if xorTip A u v x then Finset.univ.filter (fun y=>xorTip A u v y ∧ A x y=true) else ∅

noncomputable def tipSign (A : V→V→Bool) (u v x : V) : ℝ := edgeWeight A u x-edgeWeight A v x

noncomputable def tipPairWeight (A : V→V→Bool) (m : ℝ) (u v x y : V) : ℝ :=
  exteriorCodegree (edgeWeight A) u v x y-m

omit [Fintype V] [DecidableEq V] in
theorem tipSign_sq (A : V→V→Bool) (u v x : V) (h : xorTip A u v x) :
    (tipSign A u v x)^2=1 := by
  obtain ⟨_,_,h⟩ := h
  cases hU : A u x <;> cases hV : A v x <;> simp [tipSign,edgeWeight,hU,hV] at h ⊢

omit [Fintype V] [DecidableEq V] in
theorem xor_edge_opposite (A : V→V→Bool) (u v x y : V)
    (hTri : Reservoir.triangleFreeBool A) (hx : xorTip A u v x) (hy : xorTip A u v y)
    (hxy : A x y=true) :
    tipSign A u v x*tipSign A u v y=-1 := by
  obtain ⟨_,_,hx⟩ := hx
  obtain ⟨_,_,hy⟩ := hy
  cases hUx : A u x <;> cases hVx : A v x <;> cases hUy : A u y <;> cases hVy : A v y <;>
    simp [tipSign,edgeWeight,hUx,hVx,hUy,hVy] at hx hy ⊢
  · exact (hTri v x y hVx hVy hxy).elim
  · exact (hTri u x y hUx hUy hxy).elim

omit [DecidableEq V] in
theorem xor_neighborhood_mem (A : V→V→Bool) (u v x y : V) :
    y∈xorNeighborhood A u v x ↔ xorTip A u v x ∧ xorTip A u v y ∧ A x y=true := by
  by_cases h : xorTip A u v x <;> simp [xorNeighborhood,h]

omit [DecidableEq V] in
theorem xorWalk_alternating_sign (A : V→V→Bool) (u v : V) (hTri : Reservoir.triangleFreeBool A)
    {k : ℕ} {x : V} {w : List V} (hw : IsHostWalkFrom (xorNeighborhood A u v) k x w)
    (hx : xorTip A u v x) :
    tipSign A u v x*tipSign A u v (w.getLastD x)=(-1:ℝ)^k := by
  induction hw with
  | zero x =>
    simpa only [List.getLastD_cons,List.getLastD_nil,pow_zero,pow_two] using tipSign_sq A u v x hx
  | @next k x y w hxy hw ih =>
    obtain ⟨_,hy,hedge⟩ := (xor_neighborhood_mem A u v x y).mp hxy
    have hs := xor_edge_opposite A u v x y hTri hx hy hedge
    have hY := ih hy
    have hp : w≠[] := by
      intro h
      have h' := hostWalk_length (xorNeighborhood A u v) hw
      simp [h] at h'
    have he : (x::w).getLastD x=w.getLastD y := by
      cases w
      · contradiction
      · simp only [List.getLastD_cons]
    rw [he,pow_succ]
    have hn := tipSign_sq A u v y hy
    calc
      _ = (tipSign A u v x*tipSign A u v y)*(tipSign A u v y*tipSign A u v (w.getLastD y)) := by
        rw [show (tipSign A u v x*tipSign A u v y)*(tipSign A u v y*tipSign A u v (w.getLastD y))=
          (tipSign A u v y)^2*(tipSign A u v x*tipSign A u v (w.getLastD y)) by ring,hn,one_mul]
      _ = _ := by rw [hs,hY,mul_comm]

theorem exterior_codegree_zero_on_edge (A : V→V→Bool) (u v x y : V)
    (hTri : Reservoir.triangleFreeBool A) (hxy : A x y=true) :
    exteriorCodegree (edgeWeight A) u v x y=0 := by
  unfold exteriorCodegree
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hx : A x z=true <;> by_cases hy : A y z=true
  · exact (hTri x y z hxy hx hy).elim
  · simp [edgeWeight,hx,hy]
  · simp [edgeWeight,hx,hy]
  · simp [edgeWeight,hx,hy]

theorem xor_length_one_center_exact (A : V→V→Bool) (m : ℝ) (u v x y : V)
    (hTri : Reservoir.triangleFreeBool A) (h : y∈xorNeighborhood A u v x) :
    tipSign A u v x*tipSign A u v y*tipPairWeight A m u v x y=m := by
  obtain ⟨hx,hy,hxy⟩ := (xor_neighborhood_mem A u v x y).mp h
  rw [xor_edge_opposite A u v x y hTri hx hy hxy,tipPairWeight,
    exterior_codegree_zero_on_edge A u v x y hTri hxy]
  ring

noncomputable def exteriorOtherWitnesses (A : V→V→Bool) (u v x y w : V) : ℝ :=
  ∑ z∈Finset.univ.erase w, if z≠u ∧ z≠v ∧ z≠x ∧ z≠y then edgeWeight A x z*edgeWeight A y z else 0

theorem xor_length_two_center_exact (A : V→V→Bool) (m : ℝ) (u v x w y : V)
    (hTri : Reservoir.triangleFreeBool A) (hSym : ∀a b,A a b=A b a) (hZ : ∀a,A a a=false)
    (hxw : w∈xorNeighborhood A u v x) (hwy : y∈xorNeighborhood A u v w) :
    tipSign A u v x*tipSign A u v y*tipPairWeight A m u v x y =
      1+(exteriorOtherWitnesses A u v x y w-m) := by
  obtain ⟨hx,hw,hxw'⟩ := (xor_neighborhood_mem A u v x w).mp hxw
  obtain ⟨_,hy,hwy'⟩ := (xor_neighborhood_mem A u v w y).mp hwy
  have hS₁ := xor_edge_opposite A u v x w hTri hx hw hxw'
  have hS₂ := xor_edge_opposite A u v w y hTri hw hy hwy'
  have hS : tipSign A u v x*tipSign A u v y=1 := by
    have h := congrArg₂ (· * ·) hS₁ hS₂
    have hr : tipSign A u v x*tipSign A u v w*(tipSign A u v w*tipSign A u v y) =
        (tipSign A u v w)^2*(tipSign A u v x*tipSign A u v y) := by ring
    dsimp only at h
    rw [hr,tipSign_sq A u v w hw,one_mul] at h
    linarith
  rw [hS,one_mul,tipPairWeight]
  have hwu : w≠u := hw.1
  have hwv : w≠v := hw.2.1
  have hwx : w≠x := fun h => by rw [h,hZ] at hxw'; contradiction
  have hwy : w≠y := fun h => by rw [h,hZ] at hwy'; contradiction
  have he : exteriorCodegree (edgeWeight A) u v x y =
      exteriorOtherWitnesses A u v x y w + 1 := by
    unfold exteriorCodegree exteriorOtherWitnesses
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w)]
    congr 1
    simp [hwu,hwv,hwx,hwy,edgeWeight,hxw',show A y w=true from (hSym y w).trans hwy']
  rw [he]
  ring

noncomputable def allSimpleXorPaths (A : V→V→Bool) (u v : V) (k : ℕ) : Finset (List V) :=
  (allHostWalk (xorNeighborhood A u v) k).filter List.Nodup

noncomputable def orderedXorPathWeight (A : V→V→Bool) (u v : V) (m : ℝ) (w : List V) : ℝ :=
  let x := w.headD u
  let y := w.getLastD v
  tipSign A u v x*tipSign A u v y*tipPairWeight A m u v x y

theorem physicalXorPath_mem (A : V→V→Bool) (u v : V) (k : ℕ) (w : List V) :
    w∈allSimpleXorPaths A u v k ↔ (∃ x,IsHostWalkFrom (xorNeighborhood A u v) k x w) ∧ w.Nodup := by
  simp [allSimpleXorPaths,allHostWalk,Finset.mem_biUnion,fixedStartHostWalk_spec]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_first (N : V→Finset V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom N k x w) (deflt : V) : w.headD deflt=x := by cases h <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_last_default_irrel (N : V→Finset V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom N k x w) (a b : V) : w.getLastD a=w.getLastD b := by
  cases h <;> simp only [List.getLastD_cons]

omit [DecidableEq V] in
theorem physicalXorPath_start_tip (A : V→V→Bool) (u v : V) (k : ℕ) (x : V) (w : List V)
    (h : IsHostWalkFrom (xorNeighborhood A u v) (k+1) x w) : xorTip A u v x := by
  cases h with
  | next hx _ => exact (xor_neighborhood_mem A u v _ _).mp hx |>.1

theorem physicalXorPath_weight_expand (A : V→V→Bool) (u v : V) (m : ℝ) (k : ℕ)
    (hk : 0<k) (hTri : Reservoir.triangleFreeBool A) (w : List V)
    (hw : w∈allSimpleXorPaths A u v k) :
    orderedXorPathWeight A u v m w=(-1:ℝ)^k*tipPairWeight A m u v (w.headD u) (w.getLastD v) := by
  obtain ⟨⟨x,hW⟩,_⟩ := (physicalXorPath_mem A u v k w).mp hw
  have hx : xorTip A u v x := by
    cases k with
    | zero => omega
    | succ j => exact physicalXorPath_start_tip A u v j x w hW
  have hT := xorWalk_alternating_sign A u v hTri hW hx
  unfold orderedXorPathWeight
  dsimp only
  rw [hostWalk_first _ _ _ _ hW u,hostWalk_last_default_irrel _ _ _ _ hW v x,hT]

theorem xorPath_length_one_sum (A : V→V→Bool) (u v : V) (m : ℝ)
    (hTri : Reservoir.triangleFreeBool A) :
    (∑ w ∈ allSimpleXorPaths A u v 1,orderedXorPathWeight A u v m w) =
      ((allSimpleXorPaths A u v 1).card:ℝ)*m := by
  rw [←nsmul_eq_mul,←Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨⟨x,hx⟩,_⟩ := (physicalXorPath_mem A u v 1 w).mp hw
  cases hx with
  | next hxy hY =>
    cases hY with
    | zero y => exact xor_length_one_center_exact A m u v _ _ hTri hxy

noncomputable def middleTipDefault (a : V) (w : List V) : V := w[1]?.getD a

theorem xorPath_length_two_sum (A : V→V→Bool) (u v : V) (m : ℝ)
    (hTri : Reservoir.triangleFreeBool A) (hSym : ∀x y,A x y=A y x) (hZ : ∀x,A x x=false) :
    (∑ w∈allSimpleXorPaths A u v 2,orderedXorPathWeight A u v m w) =
      ((allSimpleXorPaths A u v 2).card:ℝ) +
      ∑ w∈allSimpleXorPaths A u v 2,(exteriorOtherWitnesses A u v (w.headD u) (w.getLastD v) (middleTipDefault u w)-m) := by
  have hh (w : List V) (hw : w∈allSimpleXorPaths A u v 2) :
      orderedXorPathWeight A u v m w=1+
        (exteriorOtherWitnesses A u v (w.headD u) (w.getLastD v) (middleTipDefault u w)-m) := by
    obtain ⟨⟨x,hx⟩,_⟩ := (physicalXorPath_mem A u v 2 w).mp hw
    cases hx with
    | next hxz hZ' =>
      cases hZ' with
      | next hzy hY =>
        cases hY with
        | zero y => exact xor_length_two_center_exact A m u v _ _ _ hTri hSym hZ hxz hzy
  rw [Finset.sum_congr rfl hh,Finset.sum_add_distrib]
  simp [nsmul_eq_mul]

end JSP960.BookPrivateCavity.SameM

