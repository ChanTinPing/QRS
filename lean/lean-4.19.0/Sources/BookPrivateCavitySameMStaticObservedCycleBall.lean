module

public import BookPrivateCavitySameMStaticObservedCycleWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

noncomputable def rootedWalksUpTo (N : V→Finset V) (r : ℕ) (x : V) : Finset (Σ _ : ℕ,List V) :=
  (Finset.range (r+1)).sigma (fun k=>fixedStartHostWalk N k x)

theorem rootedWalksUpTo_count (N : V→Finset V) (D : ℕ) (hD : ∀ x,(N x).card≤D)
    (r : ℕ) (x : V) :
    (rootedWalksUpTo N r x).card≤(r+1)*(max D 1)^r := by
  unfold rootedWalksUpTo
  rw [Finset.card_sigma]
  have hb (j : ℕ) (hj : j∈Finset.range (r+1)) : (fixedStartHostWalk N j x).card≤(max D 1)^r := by
    have h := fixedStartHostWalk_count N (max D 1) (fun y=>(hD y).trans (le_max_left _ _)) j x
    exact h.trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  exact (Finset.sum_le_sum hb).trans_eq (by simp [nsmul_eq_mul])

noncomputable def hostBallFrom (N : V→Finset V) (r : ℕ) (x : V) : Finset V :=
  (rootedWalksUpTo N r x).image (fun t=>t.2.getLastD x)

theorem hostBallFrom_count (N : V→Finset V) (D : ℕ) (hD : ∀ x,(N x).card≤D)
    (r : ℕ) (x : V) :
    (hostBallFrom N r x).card≤(r+1)*(max D 1)^r :=
  Finset.card_image_le.trans (rootedWalksUpTo_count N D hD r x)

theorem hostBallFrom_mem (N : V→Finset V) (r : ℕ) (x y : V) :
    y∈hostBallFrom N r x ↔ ∃ k≤r, ∃ w,IsHostWalkFrom N k x w ∧ w.getLastD x=y := by
  unfold hostBallFrom rootedWalksUpTo
  constructor
  · intro he
    obtain ⟨⟨k,w⟩,hw,hEnd⟩ := Finset.mem_image.mp he
    obtain ⟨hK,hW⟩ := Finset.mem_sigma.mp hw
    exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hK),w,(fixedStartHostWalk_spec _ _ _ _).mp hW,hEnd⟩
  · rintro ⟨k,hK,w,hW,hEnd⟩
    exact Finset.mem_image.mpr ⟨⟨k,w⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK),(fixedStartHostWalk_spec _ _ _ _).mpr hW⟩,hEnd⟩

theorem start_mem_ball_from_any_visited (N : V→Finset V)
    (hSym : ∀ x y,y∈N x→x∈N y) {r k : ℕ} (hK : k≤r)
    {x : V} {w : List V} (hw : IsHostWalkFrom N k x w) {y : V} (hy : y∈w) :
    x∈hostBallFrom N r y := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hy
  have hLen := hostWalk_length _ hw
  obtain ⟨hp,hEnd⟩ := hostWalk_prefix_to_index N hw i hi
  have hr := hostWalk_reverse_to_start N hSym hp x
  rw [hEnd,he] at hr
  have hLast : ((w.take (i+1)).reverse).getLastD y=x := by
    have hH := hostWalk_first N i x _ hp y
    rw [List.getLastD_eq_getLast?,List.getLast?_reverse]
    cases hP : w.take (i+1) with
    | nil =>
      have h := hostWalk_length _ hp
      rw [hP] at h
      simp at h
    | cons a as =>
      change a=x
      simpa [hP] using hH
  exact (hostBallFrom_mem _ _ _ _).mpr ⟨i,by omega,_,hr,hLast⟩

noncomputable def hostBallFromCycles (N : V→Finset V) (r : ℕ) (C : List V) : Finset V :=
    C.toFinset.biUnion (hostBallFrom N r)

theorem hostBallFromCycles_count (N : V→Finset V) (D : ℕ) (hD : ∀ x,(N x).card≤D)
    (r : ℕ) (C : List V) :
    (hostBallFromCycles N r C).card≤C.length*((r+1)*(max D 1)^r) := by
  unfold hostBallFromCycles
  have ha := Finset.card_biUnion_le (s:=C.toFinset) (t:=hostBallFrom N r)
  refine ha.trans ((Finset.sum_le_sum (fun x (_ : x∈C.toFinset)=>hostBallFrom_count N D hD r x)).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le C)


variable [Fintype V]

abbrev RootedWalkPair (V : Type*) := Σ _ : V, (Σ _ : ℕ,List V) × (Σ _ : ℕ,List V)

noncomputable def rootedDuplicatePairs (N : V→Finset V) (r : ℕ) : Finset (RootedWalkPair V) :=
  Finset.univ.sigma (fun x=>((rootedWalksUpTo N r x)×ˢ(rootedWalksUpTo N r x)).filter
    (fun pq=>pq.1.2.Nodup ∧ pq.2.2.Nodup ∧ pq.1.2≠pq.2.2 ∧ pq.1.2.getLastD x=pq.2.2.getLastD x))

noncomputable def cycleNearPairCover (N : V→Finset V) (r : ℕ) (c : List V) :
    Finset (RootedWalkPair V) :=
  (hostBallFromCycles N r c).sigma (fun x=>(rootedWalksUpTo N r x)×ˢ(rootedWalksUpTo N r x))

omit [Fintype V] in
theorem cycleNearPairCover_card (N : V→Finset V) (D : ℕ) (hD : ∀ x,(N x).card≤D)
    (r : ℕ) (c : List V) :
    (cycleNearPairCover N r c).card≤c.length*((r+1)*(max D 1)^r)^3 := by
  let B := (r+1)*(max D 1)^r
  unfold cycleNearPairCover
  rw [Finset.card_sigma]
  simp only [Finset.card_product]
  refine (Finset.sum_le_sum (g:=fun _=>B*B) (fun x (_ : x∈hostBallFromCycles N r c)=>?_)).trans ?_
  · exact Nat.mul_le_mul (rootedWalksUpTo_count N D hD r x) (rootedWalksUpTo_count N D hD r x)
  · simp only [Finset.sum_const,nsmul_eq_mul]
    change (hostBallFromCycles N r c).card*(B*B)≤_
    refine (Nat.mul_le_mul_right (B*B) (hostBallFromCycles_count N D hD r c)).trans_eq ?_
    change c.length*B*(B*B)=c.length*B^3
    ring

theorem rootedDuplicatePairs_small_cycle_cover (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,y∈N x→G.Adj x y) (hG : ∀ x y,G.Adj x y→y∈N x)
    (hSym : ∀ x y,y∈N x→x∈N y) (r : ℕ) :
    rootedDuplicatePairs N r⊆
      (Finset.Icc 3 (2*r+2)).biUnion (fun k=>(simpleCycleTailRoster N k).biUnion (cycleNearPairCover N r)) := by
  classical
  rintro ⟨x,⟨k,w⟩,⟨l,t⟩⟩ hx
  have hF := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2)
  obtain ⟨hW,hT⟩ := Finset.mem_product.mp hF.1
  obtain ⟨hwN,htN,hne,hEnd⟩ := hF.2
  obtain ⟨hk,hw⟩ := Finset.mem_sigma.mp hW
  obtain ⟨hl,ht⟩ := Finset.mem_sigma.mp hT
  have hk' : k≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hl' : l≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hw' := (fixedStartHostWalk_spec _ _ _ _).mp hw
  have ht' := (fixedStartHostWalk_spec _ _ _ _).mp ht
  obtain ⟨a,p,hP,hLen⟩ := unequal_host_paths_force_local_cycle G N hAdj hk' hl' hw' ht'
    hwN htN rfl hEnd.symm hne
  obtain ⟨c,hC,hs⟩ := simpleCycleTailRoster_of_induced_cycle G N hG _ p hP
  obtain ⟨b,hB,_,_⟩ := (simpleCycleTailRoster_mem _ _ _).mp hC
  have start_mem {j : ℕ} {y : V} {s : List V} (h : IsHostWalkFrom N j y s) : y∈s := by
    cases h <;> exact List.mem_cons_self
  have hIn : b∈c := start_mem hB
  have hi := hs b hIn
  have hBall : x∈hostBallFromCycles N r c := by
    refine Finset.mem_biUnion.mpr ⟨b,List.mem_toFinset.mpr hIn,?_⟩
    rcases Finset.mem_union.mp hi with h|h
    · exact start_mem_ball_from_any_visited N hSym hk' hw' (List.mem_toFinset.mp h)
    · exact start_mem_ball_from_any_visited N hSym hl' ht' (List.mem_toFinset.mp h)
  refine Finset.mem_biUnion.mpr ⟨p.length,Finset.mem_Icc.mpr ⟨hP.three_le_length,hLen⟩,?_⟩
  exact Finset.mem_biUnion.mpr ⟨c,hC,Finset.mem_sigma.mpr ⟨hBall,hF.1⟩⟩

theorem rootedDuplicatePairs_cycle_count_bound (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,y∈N x→G.Adj x y) (hG : ∀ x y,G.Adj x y→y∈N x)
    (hSym : ∀ x y,y∈N x→x∈N y) (r D : ℕ) (hD : ∀ x,(N x).card≤D) :
    (rootedDuplicatePairs N r).card≤
      ((2*r+2)*((r+1)*(max D 1)^r)^3)*
        ∑ k∈Finset.Icc 3 (2*r+2),(simpleCycleTailRoster N k).card := by
  classical
  refine (Finset.card_le_card (rootedDuplicatePairs_small_cycle_cover G N hAdj hG hSym r)).trans
    (Finset.card_biUnion_le.trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  refine (Finset.card_biUnion_le).trans ?_
  have hb : ∀ c∈simpleCycleTailRoster N k,
      (cycleNearPairCover N r c).card≤(2*r+2)*((r+1)*(max D 1)^r)^3 := by
    intro c hc
    obtain ⟨x,h,_⟩ := (simpleCycleTailRoster_mem _ _ _).mp hc
    have hh := hostWalk_length N h
    have hu : c.length≤2*r+2 := by
      have := (Finset.mem_Icc.mp hk).1
      have := (Finset.mem_Icc.mp hk).2
      omega
    exact (cycleNearPairCover_card N D hD r c).trans (Nat.mul_le_mul_right _ hu)
  exact (Finset.sum_le_sum hb).trans_eq (by simp [nsmul_eq_mul,mul_comm])


abbrev RootedWalkMark (V : Type*) := Σ _ : V, Σ _ : List V,V

noncomputable def staleChordMarkRoster (A : V→V→Bool) (u v : V) (L : ℕ) : Finset (RootedWalkMark V) :=
  Finset.univ.sigma (fun x=>
    ((fixedStartHostWalk (xorNeighborhood A u v) L x).filter List.Nodup).sigma
      (fun w=>staleChordWitnessRoster A u v w))

noncomputable def cycleNearMarkCover (N : V→Finset V) (L : ℕ) (c : List V) : Finset (RootedWalkMark V) :=
  (hostBallFromCycles N L c).sigma (fun x=>(fixedStartHostWalk N L x).sigma List.toFinset)

omit [Fintype V] in
theorem cycleNearMarkCover_card (N : V→Finset V) (D : ℕ) (hD : ∀ x,(N x).card≤D)
    (L : ℕ) (c : List V) :
    (cycleNearMarkCover N L c).card≤c.length*((L+1)*(max D 1)^L)^2 := by
  let B := (L+1)*(max D 1)^L
  unfold cycleNearMarkCover
  simp_rw [Finset.card_sigma]
  have hS (x : V) : (∑ w∈fixedStartHostWalk N L x,w.toFinset.card)≤B := by
    calc
      _ ≤ ∑ _w∈fixedStartHostWalk N L x,(L+1) := by
        refine Finset.sum_le_sum (fun w hw=>?_ )
        exact (List.toFinset_card_le w).trans_eq (fixedStartHostWalk_length N L x hw)
      _ = (fixedStartHostWalk N L x).card*(L+1) := by simp [nsmul_eq_mul]
      _ ≤ B := by
        exact (Nat.mul_le_mul_right _ (fixedStartHostWalk_count N (max D 1)
          (fun y=>(hD y).trans (le_max_left _ _)) L x)).trans_eq (mul_comm _ _)
  refine (Finset.sum_le_sum (fun x (_ : x∈hostBallFromCycles N L c)=>hS x)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  refine (Nat.mul_le_mul_right B (hostBallFromCycles_count N D hD L c)).trans_eq ?_
  change c.length*B*B=c.length*B^2
  ring

theorem staleChordMarkRoster_small_cycle_cover (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (u v : V) (L : ℕ) (hL : 3≤L) :
    staleChordMarkRoster A u v L⊆
      (Finset.Icc 3 (2*L+2)).biUnion (fun k=>
        (simpleCycleTailRoster (xorNeighborhood A u v) k).biUnion (cycleNearMarkCover (xorNeighborhood A u v) L)) := by
  classical
  let N := xorNeighborhood A u v
  let G := neighborSimpleGraph N (xorNeighborhood_symmetric A hA u v)
    (fun x hx=>Bool.noConfusion ((hLoop x).symm.trans ((xor_neighborhood_mem _ _ _ _ _).mp hx).2.2))
  rintro ⟨x,w,z⟩ hm
  obtain ⟨hw,hz⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hm).2
  obtain ⟨hW,hND⟩ := Finset.mem_filter.mp hw
  have ht := (fixedStartHostWalk_spec _ _ _ _).mp hW
  have hw' : w∈allSimpleXorPaths A u v L := (physicalXorPath_mem _ _ _ _ _).mpr ⟨⟨x,ht⟩,hND⟩
  obtain ⟨S,hS,a,p,hP,hLen⟩ := stale_actualChord_forces_localXorCycle A hA hLoop u v L hL w z hw' hz
  let hp : (G.induce (↑S : Set V)).Walk a a := p
  have hP' : hp.IsCycle := hP
  obtain ⟨c,hC,hs⟩ := simpleCycleTailRoster_of_induced_cycle G N (fun _ _ h=>h) _ hp hP'
  obtain ⟨b,hB,_,_⟩ := (simpleCycleTailRoster_mem _ _ _).mp hC
  have start_mem {j : ℕ} {y : V} {s : List V} (h : IsHostWalkFrom N j y s) : y∈s := by
    cases h <;> exact List.mem_cons_self
  have hIn := start_mem hB
  have hBall : x∈hostBallFromCycles N L c :=
    Finset.mem_biUnion.mpr ⟨b,List.mem_toFinset.mpr hIn,
      start_mem_ball_from_any_visited N (xorNeighborhood_symmetric A hA u v) (le_refl L) ht
        (List.mem_toFinset.mp (hS (hs b hIn)))⟩
  have hzW := (Finset.mem_filter.mp hz).2
  refine Finset.mem_biUnion.mpr ⟨p.length,Finset.mem_Icc.mpr ⟨hP.three_le_length,hLen⟩,?_⟩
  exact Finset.mem_biUnion.mpr ⟨c,hC,Finset.mem_sigma.mpr ⟨hBall,
    Finset.mem_sigma.mpr ⟨hW,List.mem_toFinset.mpr hzW⟩⟩⟩

theorem staleChordMarkRoster_cycle_count_bound (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (u v : V) (L : ℕ) (hL : 3≤L)
    (D : ℕ) (hD : ∀ x,(xorNeighborhood A u v x).card≤D) :
    (staleChordMarkRoster A u v L).card≤
      ((2*L+2)*((L+1)*(max D 1)^L)^2)*
        ∑ k∈Finset.Icc 3 (2*L+2),(simpleCycleTailRoster (xorNeighborhood A u v) k).card := by
  classical
  let N := xorNeighborhood A u v
  refine (Finset.card_le_card (staleChordMarkRoster_small_cycle_cover A hA hLoop u v L hL)).trans
    (Finset.card_biUnion_le.trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  refine (Finset.card_biUnion_le).trans ?_
  have hb : ∀ c∈simpleCycleTailRoster N k,
      (cycleNearMarkCover N L c).card≤(2*L+2)*((L+1)*(max D 1)^L)^2 := by
    intro c hc
    obtain ⟨x,h,_⟩ := (simpleCycleTailRoster_mem _ _ _).mp hc
    have hh := hostWalk_length N h
    have hu : c.length≤2*L+2 := by
      have := (Finset.mem_Icc.mp hk).1
      have := (Finset.mem_Icc.mp hk).2
      omega
    exact (cycleNearMarkCover_card N D hD L c).trans (Nat.mul_le_mul_right _ hu)
  exact (Finset.sum_le_sum hb).trans_eq (by simp [nsmul_eq_mul,mul_comm,N])


theorem staleChordMarkRoster_card_exact (A : V→V→Bool) (u v : V) (L : ℕ) :
    (staleChordMarkRoster A u v L).card=∑ w∈allSimpleXorPaths A u v L,(staleChordWitnessRoster A u v w).card := by
  classical
  let N := xorNeighborhood A u v
  let P (x : V) := (fixedStartHostWalk N L x).filter List.Nodup
  have hU : allSimpleXorPaths A u v L=Finset.univ.biUnion P := by
    ext w
    simp [P,N,allSimpleXorPaths,allHostWalk,Finset.mem_biUnion,and_left_comm,and_comm]
  have dis (x y : V) (_ : x∈Finset.univ) (_ : y∈Finset.univ) (hxy : x≠y) :
      Disjoint (P x) (P y) := by
    apply Finset.disjoint_left.mpr
    intro w hw hx
    have hW := (fixedStartHostWalk_spec _ _ _ _).mp (Finset.mem_filter.mp hw).1
    have hX := (fixedStartHostWalk_spec _ _ _ _).mp (Finset.mem_filter.mp hx).1
    exact hxy ((hostWalk_first N L x w hW u).symm.trans (hostWalk_first N L y w hX u))
  unfold staleChordMarkRoster
  simp_rw [Finset.card_sigma]
  rw [hU,Finset.sum_biUnion]
  intro x hx y hy hxy
  exact dis x y hx hy hxy

theorem physicalStaleChordCount_from_cycles (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (L : ℕ) (hL : 3≤L) (D : ℕ)
    (hD : ∀ u v x,(xorNeighborhood A u v x).card≤D) :
    physicalStaleChordCount A L≤
      ((2*L+2)*((L+1)*(max D 1)^L)^2:ℝ)*
        ∑ u,∑ v,∑ k∈Finset.Icc 3 (2*L+2),((simpleCycleTailRoster (xorNeighborhood A u v) k).card:ℝ) := by
  unfold physicalStaleChordCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have h := staleChordMarkRoster_cycle_count_bound A hA hLoop u v L hL D (hD u v)
  rw [staleChordMarkRoster_card_exact] at h
  exact_mod_cast h


def sameKeyOrderedDistinctPairs {E K : Type*} [DecidableEq E] [DecidableEq K] (U : Finset E) (key : E→K) :
    Finset (E×E) := U.offDiag.filter (fun p=>key p.1=key p.2)

theorem sameKeyOrderedDistinctPairs_card {E K : Type*} [DecidableEq E] [DecidableEq K]
    (U : Finset E) (key : E→K) :
    ((sameKeyOrderedDistinctPairs U key).card:ℝ)=
      ∑ z∈U.image key,((U.filter (fun p=>key p=z)).card:ℝ)*
        (((U.filter (fun p=>key p=z)).card:ℝ)-1) := by
  let C := sameKeyOrderedDistinctPairs U key
  have hC (p : E×E) (hp : p∈C) : key p.1∈U.image key :=
    Finset.mem_image_of_mem key (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
  have hEq (z : K) : C.filter (fun p=>key p.1=z)=(U.filter (fun p=>key p=z)).offDiag := by
    ext p
    simp only [C,sameKeyOrderedDistinctPairs,Finset.mem_filter,Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨⟨h₁,h₂,h₃⟩,h₄⟩,h₅⟩
      exact ⟨⟨h₁,h₅⟩,⟨h₂,h₄.symm.trans h₅⟩,h₃⟩
    · rintro ⟨⟨h₁,h₄⟩,⟨h₂,h₅⟩,h₃⟩
      exact ⟨⟨⟨h₁,h₂,h₃⟩,h₄.trans h₅.symm⟩,h₄⟩
  change (C.card:ℝ)=_
  rw [←show (∑ _∈C,(1:ℝ))=(C.card:ℝ) by simp]
  rw [←Finset.sum_fiberwise_of_maps_to (g:=fun p : E×E=>key p.1) hC]
  apply Finset.sum_congr rfl
  intro z _
  rw [hEq,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.offDiag_card]
  let n := (U.filter (fun p=>key p=z)).card
  have hn : n≤n*n := by by_cases h : n=0 <;> nlinarith
  change ((n*n-n:ℕ):ℝ)=(n:ℝ)*((n:ℝ)-1)
  rw [Nat.cast_sub hn,Nat.cast_mul]
  ring

theorem nearPairDuplicateMass_le_pair_card (A : V→V→Bool) (u v : V) (m : ℝ) (r : ℕ)
    (B : ℝ) (hB : ∀ z∈xorNearPairs A u v r,|globalTipWeight A u v m z|≤B) :
    nearPairDuplicateMass A u v m r≤
      B*((sameKeyOrderedDistinctPairs (xorPathsUpTo A u v r) (xorEndpoints u v)).card:ℝ) := by
  unfold nearPairDuplicateMass
  rw [sameKeyOrderedDistinctPairs_card,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
  have hs : 1≤((xorPathsUpTo A u v r).filter (fun w=>xorEndpoints u v w=z)).card :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,he⟩⟩
  have hS : (1:ℝ)≤((xorPathsUpTo A u v r).filter (fun w=>xorEndpoints u v w=z)).card :=
    by exact_mod_cast hs
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB z hz) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hS))


theorem actualNearDistinctPairs_le_rootedDuplicatePairs (A : V→V→Bool) (u v : V) (r : ℕ) :
    (sameKeyOrderedDistinctPairs (xorPathsUpTo A u v r) (xorEndpoints u v)).card≤
      (rootedDuplicatePairs (xorNeighborhood A u v) r).card := by
  classical
  let N := xorNeighborhood A u v
  let f (p : (Σ _ : ℕ,List V)×(Σ _ : ℕ,List V)) : RootedWalkPair V :=
    ⟨p.1.2.headD u,p.1,p.2⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨⟨k,w⟩,⟨l,t⟩⟩ hp
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,ht,hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hk,hW⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hl,hT⟩ := Finset.mem_sigma.mp ht
    obtain ⟨⟨x,hx⟩,hwN⟩ := (physicalXorPath_mem A u v k w).mp hW
    obtain ⟨⟨y,hy⟩,htN⟩ := (physicalXorPath_mem A u v l t).mp hT
    have hX : w.headD u=x := hostWalk_first N k x w hx u
    have hY : t.headD u=y := hostWalk_first N l y t hy u
    have hxy : x=y := hX.symm.trans ((congrArg Prod.fst hKey).trans hY)
    have hy' : IsHostWalkFrom N l x t := hxy.symm ▸ hy
    have hwFC : (⟨k,w⟩ : Σ _ : ℕ,List V)∈rootedWalksUpTo N r x :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),
        (fixedStartHostWalk_spec _ _ _ _).mpr hx⟩
    have htFC : (⟨l,t⟩ : Σ _ : ℕ,List V)∈rootedWalksUpTo N r x :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2),
        (fixedStartHostWalk_spec _ _ _ _).mpr hy'⟩
    have hEnd : w.getLastD x=t.getLastD x := by
      rw [hostWalk_last_default_irrel N k x w hx x v,hostWalk_last_default_irrel N l x t hy' x v]
      exact congrArg Prod.snd hKey
    have hWne : w≠t := by
      intro hwt
      have hwL := hostWalk_length _ hx
      have htL := hostWalk_length _ hy
      have hkl : k=l := by rw [hwt] at hwL; omega
      exact hne (Sigma.ext hkl (heq_of_eq hwt))
    unfold f
    dsimp only
    rw [hX]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hwFC,htFC⟩,hwN,htN,hWne,hEnd⟩⟩
  · intro x _ y _ h
    exact congrArg Sigma.snd h

theorem nearPairDuplicateMass_cycle_bound (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (u v : V) (m : ℝ) (r D : ℕ) (B : ℝ) (hB0 : 0≤B)
    (hB : ∀ z∈xorNearPairs A u v r,|globalTipWeight A u v m z|≤B)
    (hD : ∀ x,(xorNeighborhood A u v x).card≤D) :
    nearPairDuplicateMass A u v m r≤
      B*((2*r+2)*((r+1)*(max D 1)^r)^3:ℕ)*
        ∑ k∈Finset.Icc 3 (2*r+2),((simpleCycleTailRoster (xorNeighborhood A u v) k).card:ℝ) := by
  let N := xorNeighborhood A u v
  let hSym : ∀ x y,y∈N x→x∈N y := xorNeighborhood_symmetric A hA u v
  let G := neighborSimpleGraph N hSym
    (fun x hx=>Bool.noConfusion ((hLoop x).symm.trans ((xor_neighborhood_mem _ _ _ _ _).mp hx).2.2))
  have h := (actualNearDistinctPairs_le_rootedDuplicatePairs A u v r).trans
    (rootedDuplicatePairs_cycle_count_bound G N (fun _ _ h=>h) (fun _ _ h=>h) hSym r D hD)
  have hh : ((sameKeyOrderedDistinctPairs (xorPathsUpTo A u v r) (xorEndpoints u v)).card:ℝ)≤
      ((2*r+2)*((r+1)*(max D 1)^r)^3:ℕ)*
        ∑ k∈Finset.Icc 3 (2*r+2),((simpleCycleTailRoster N k).card:ℝ) := by
    exact_mod_cast h
  exact (nearPairDuplicateMass_le_pair_card A u v m r B hB).trans
    ((mul_le_mul_of_nonneg_left hh hB0).trans_eq (by rw [mul_assoc]))

end JSP960.BookPrivateCavity.SameM
