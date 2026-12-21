module

public import TrueFourCycleIndependentOffNativeMinimalDisjointThickActualGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def OffNativeDualArmSwitchLocks (root : Edge) (V W : DegreeGateWord) (k : ℕ) : Prop :=
  ∃ S T : Option (Bool×ℕ),
    (∀ j<V.length-k,j≠0 →
      (∀ i,(S=some (true,i) ∨ T=some (true,i)) → j≠i ∧ j≠i+1) →
      ∀ b,(degreeGateOrientedWords root V)[k+j]?=some b→b.2=true) ∧
    (∀ j<W.length-k,j≠0 →
      (∀ i,(S=some (false,i) ∨ T=some (false,i)) → j≠i ∧ j≠i+1) →
      ∀ b,(degreeGateOrientedWords root W)[k+j]?=some b→b.2=true)

theorem off_native_dual_locks_plan (root : Edge) (V W : DegreeGateWord) (k : ℕ)
    (hk : k≤V.length) (hk' : k≤W.length) (h : OffNativeDualArmSwitchLocks root V W k) :
    degreeGatePhysicalForkCode root V W k hk∈offNativeMinimalSixSlotPlans k (V.length-k) (W.length-k) := by
  obtain ⟨S,T,hL,hR⟩ := h
  exact off_native_actual_merged_two_switch_plan root V W k hk hk' S T hL hR

private def offNativeSwitchFlip (s : Option (Bool×ℕ)) := s.map fun j=>(!j.1,j.2)

private theorem off_native_switch_flip_eq (s : Option (Bool×ℕ)) (b : Bool) (i : ℕ) :
    offNativeSwitchFlip s=some (b,i) ↔ s=some (!b,i) := by
  cases s with
  | none => simp [offNativeSwitchFlip]
  | some uv =>
    rcases uv with ⟨u,v⟩
    cases b <;> cases u <;> simp [offNativeSwitchFlip]

/-- Swap only arm presentation, never the accepted prefix or its
age order. Each original ordered plan is admitted with its own
orientation and same two genuine switch births. -/
theorem off_native_dual_locks_swap (root : Edge) (V W : DegreeGateWord) (k : ℕ)
    (h : OffNativeDualArmSwitchLocks root V W k) :
    OffNativeDualArmSwitchLocks root W V k := by
  obtain ⟨S,T,hL,hR⟩ := h
  refine ⟨offNativeSwitchFlip S,offNativeSwitchFlip T,?_,?_⟩
  · intro j hj h0 hEx
    apply hR j hj h0
    intro i hi
    apply hEx i
    exact hi.elim (fun h=>Or.inl ((off_native_switch_flip_eq S true i).mpr h))
      (fun h=>Or.inr ((off_native_switch_flip_eq T true i).mpr h))
  · intro j hj h0 hEx
    apply hL j hj h0
    intro i hi
    apply hEx i
    exact hi.elim (fun h=>Or.inl ((off_native_switch_flip_eq S false i).mpr h))
      (fun h=>Or.inr ((off_native_switch_flip_eq T false i).mpr h))

/-- Actual retained arms: the earlier identified endpoint x is on
the left and the repeated birth z on the right. The opposite
ordered roster is reserved for the outer swap, not folded here. -/
theorem off_native_actual_ordinary_spoke_dual_locks
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (s t e f : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph) (he : e∈C.graph) (hf : f∈C.graph)
    (A B : List (Offer×Edge)) (hA : OffShortAtlasArm C s A e) (hB : OffShortAtlasArm C t B f)
    (k : ℕ) (hS : (degreeGateResourceAddress C hs s hs₀).length=k)
    (hT : (degreeGateResourceAddress C hs t ht₀).length=k)
    (hCut : ∀ j,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j↔j<k)
    (x y : ℕ) (z : Offer) (hzR : z∈C.roster) (hAge : x<z.c)
    (hx : x∈offExposeEndpoints e) (hz : z.c∈offExposeEndpoints f)
    (hy : y∈offExposeEndpoints (degreeGateBirthParent z))
    (hEdge : canonicalEdge x y∈degreeGatePositiveSupport
      ((degreeGateAncestralBirths C hs e he).toFinset∪(degreeGateAncestralBirths C hs f hf).toFinset))
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    OffNativeDualArmSwitchLocks root V W k := by
  intro V W
  let X := (degreeGateAncestralBirths C hs e he).toFinset
  let Y := (degreeGateAncestralBirths C hs f hf).toFinset
  have hE := off_short_actual_atlas_arm_address C hs s e A hA hs₀ he
  have hF := off_short_actual_atlas_arm_address C hs t f B hB ht₀ hf
  have hAL : V.length-k=A.length := by unfold V; rw [hE,List.length_append,hS]; simp [offShortAtlasPaintArm]
  have hBL : W.length-k=B.length := by unfold W; rw [hF,List.length_append,hT]; simp [offShortAtlasPaintArm]
  have hTop := off_native_actual_common_exit_same_top C hs s t e f hs₀ ht₀ he hf A B hA hB k hS hT
    (fun i hi=>(hCut i).mpr hi)
  have hZeroLeft (hOld : x≤s.2) := off_native_actual_arm_zero_switch C hs s e hs₀ he A hA
    x hOld hx root h0 h1
  by_cases hzOld : z.c≤t.2
  · have hL := hZeroLeft (by omega)
    have hR := off_native_actual_arm_zero_switch C hs t f ht₀ hf B hB z.c hzOld hz root h0 h1
    rw [hS] at hL
    rw [hT] at hR
    exact ⟨none,none,
      (fun i hi h _=>hL i (hAL ▸ hi) h), (fun i hi h _=>hR i (hBL ▸ hi) h)⟩
  have hzNew : t.2<z.c := lt_of_not_ge hzOld
  obtain ⟨z',g,hz',hzTop⟩ := off_native_new_terminal_actual_suffix_birth C t f B hB ht₀ z.c hzNew hz
  have hYG := degree_gate_ancestral_births_geom C hs f hf
  have hXG := degree_gate_ancestral_births_geom C hs e he
  have hz'Y : z'∈Y := by
    apply List.mem_toFinset.mpr
    rw [off_native_actual_atlas_ancestry_append C hs t f B hB ht₀ hf]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(z',g),hz',rfl⟩)
  have hzEq : z'=z := hUnique _ (hYG.1 hz'Y) _ hzR hzTop
  subst z'
  obtain ⟨iz,_,hAtZ,_,_,_⟩ := off_native_atlas_parent_child_at_named_birth C t f B hB z g hz'
  have hyY : y∈degreeGateEdgeVertices (degreeGatePositiveSupport Y) :=
    mem_biUnion.mpr ⟨degreeGateBirthParent z,hYG.2.1 _ hz'Y,hy⟩
  have hyAge : y<z.c := by
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hy
    exact hy.elim (fun h=>h.symm ▸ z.ab.trans z.bc) (fun h=>h.symm ▸ z.bc)
  have hOneRight (hOld : y≤t.2) := off_native_actual_arm_one_switch C hs t f ht₀ hf B hB y iz z g hAtZ
    hOld hy hz root h0 h1
  by_cases hxOld : x≤s.2
  · have hL := hZeroLeft hxOld
    rw [hS] at hL
    by_cases hyOld : y≤t.2
    · have hR := hOneRight hyOld
      rw [hT] at hR
      exact ⟨some (false,iz),none,
        (fun i hi h _=>hL i (hAL ▸ hi) h),
        (fun i hi h hNo=>hR i (hBL ▸ hi) h (hNo iz (Or.inl rfl)).1 (hNo iz (Or.inl rfl)).2)⟩
    · have hyNew : t.2<y := lt_of_not_ge hyOld
      have hxy : x<y := by omega
      have hyTwo : 2≤y := by have H := (C.ord t ht₀).1; omega
      obtain ⟨qy,hqy,hqyTop,hParent⟩ := off_native_ordinary_edge_birth_at_larger (X∪Y) x y hxy hyTwo hEdge
      have hqyY : qy∈Y := by
        rcases mem_union.mp hqy with hqX|hqY
        · exact off_native_shared_positive_vertex_same_birth C hUnique X Y hXG.1 hYG.1
            hYG.2.1 qy hqX (by rwa [hqyTop])
        · exact hqY
      obtain ⟨iy,c,hAtY⟩ := off_native_actual_new_ancestor_suffix_slot C hs t f B hB ht₀ hf qy
        (List.mem_toFinset.mp hqyY) (by rwa [hqyTop])
      have hi : iy< iz := off_native_atlas_slot_order_of_birth_ages C t f B hB iy iz qy z c g hAtY hAtZ
        (by rwa [hqyTop])
      have hXP : x∈offExposeEndpoints (degreeGateBirthParent qy) := by
        simpa [offExposeEndpoints,degreeGateBirthParent,eq_comm] using hParent
      have hR := off_native_actual_arm_two_switch C hs t f ht₀ hf B hB x iy iz qy z c g hAtY hAtZ hi
        (by omega) hXP (by rwa [hqyTop]) hz root h0 h1
      rw [hT] at hR
      exact ⟨some (false,iy),some (false,iz),
        (fun i hi h _=>hL i (hAL ▸ hi) h), (fun i hi h hNo=>
          hR i (hBL ▸ hi) h (hNo iy (Or.inl rfl)).1 (hNo iy (Or.inl rfl)).2
            (hNo iz (Or.inr rfl)).1 (hNo iz (Or.inr rfl)).2)⟩
  · have hxNew : s.2<x := lt_of_not_ge hxOld
    obtain ⟨qx,c,hqx,hqxTop⟩ := off_native_new_terminal_actual_suffix_birth C s e A hA hs₀ x hxNew hx
    obtain ⟨ix,_,hAtX,_,_,_⟩ := off_native_atlas_parent_child_at_named_birth C s e A hA qx c hqx
    have hqxX : qx∈X := by
      apply List.mem_toFinset.mpr
      rw [off_native_actual_atlas_ancestry_append C hs s e A hA hs₀ he]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(qx,c),hqx,rfl⟩)
    have hxX : x∈degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
      rw [degree_gate_ancestral_vertices_eq _ hXG.2.1,←hqxTop]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hqxX))
    obtain ⟨hyS,hyT⟩ := off_native_opposite_birth_ordinary_parent_old C hs hUnique e f s t he hf hs₀ ht₀
      (offShortAtlasPaintArm C A) (offShortAtlasPaintArm C B) k x y hE hF hS hT hCut hxX hxNew hyY hEdge
    have hxTwo : 2≤x := by have H := (C.ord s hs₀).1; omega
    obtain ⟨qx',hqx',hqTop,hPar⟩ := off_native_ordinary_edge_birth_at_larger (X∪Y) y x
      (hyS.trans_lt hxNew) hxTwo (by simpa [canonicalEdge,min_comm,max_comm] using hEdge)
    have hp : qx'=qx := hUnique _ ((union_subset hXG.1 hYG.1) hqx') _ (hXG.1 hqxX)
      (hqTop.trans hqxTop.symm)
    subst qx'
    have hyP : y∈offExposeEndpoints (degreeGateBirthParent qx) := by
      simpa [offExposeEndpoints,degreeGateBirthParent,eq_comm] using hPar
    have hL := off_native_actual_arm_one_switch C hs s e hs₀ he A hA y ix qx c hAtX
      hyS hyP (by rwa [hqxTop]) root h0 h1
    have hR := hOneRight hyT
    rw [hS] at hL
    rw [hT] at hR
    exact ⟨some (true,ix),some (false,iz),
      (fun i hi h hNo=>hL i (hAL ▸ hi) h (hNo ix (Or.inl rfl)).1 (hNo ix (Or.inl rfl)).2),
      (fun i hi h hNo=>hR i (hBL ▸ hi) h (hNo iz (Or.inr rfl)).1 (hNo iz (Or.inr rfl)).2)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
