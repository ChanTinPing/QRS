module

public import BookPrivateCavitySameMStaticObservedAnyParityCross
public import BookPrivateCavitySameMStaticActualCoverMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rowSameComponentMarks (A : V→V→Bool) (X : RowState V)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (s : ℕ) : Finset (Fin s→V×V) := by
  classical
  exact Finset.univ.filter (fun t=>∃ j : V,∀ i,
    rowExclusive X (t i).1 ∧ rowExclusive X (t i).2 ∧
    rowXorComp A X hs hl (t i).1=j ∧ rowXorComp A X hs hl (t i).2=j)

theorem row_same_component_mark_power (A : V→V→Bool) (X : RowState V)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (s : ℕ) (j : V) :
    (restrictedComponentSize (rowExclusiveSupport X) (rowXorComp A X hs hl) j)^(2*s)≤
      ((rowSameComponentMarks A X hs hl s).card:ℝ) := by
  classical
  let R := (rowExclusiveSupport X).filter (fun a=>rowXorComp A X hs hl a=j)
  have hSub : pairedMarks R s⊆rowSameComponentMarks A X hs hl s := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,j,?_⟩
    have hh := (Finset.mem_filter.mp ht).2
    intro i
    have h₁ := Finset.mem_filter.mp (hh i).1
    have h₂ := Finset.mem_filter.mp (hh i).2
    exact ⟨(Finset.mem_filter.mp h₁.1).2,(Finset.mem_filter.mp h₂.1).2,h₁.2,h₂.2⟩
  have h := Finset.card_le_card hSub
  rw [pairedMarks_card] at h
  change ((R.card:ℝ)^(2*s))≤_
  exact_mod_cast h

noncomputable def frozenOneSeedCover (F : Finset (Sym2 V)) (s K : ℕ) (uv : Bool)
    (d parity : ℕ) (X : RowState V) : Finset (Fin s→V×V) := by
  classical
  exact ((combinedForestRoster F s K).filter (fun P=>P.1.card=1)).biUnion fun P=>
    if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2) then
      pairedMarks (forestTouched P.1 P.2.2.1) s else ∅

theorem actual_row_single_seed_mask_witness (A : V→V→Bool) (X : RowState V)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (s K : ℕ) (hS : 0<s)
    (hNo : ∀ x w,IsHostWalkFrom (rowXorNeighbors A X) (K+1) x w→¬w.Nodup)
    (t : Fin s→V×V) (ht : t∈rowSameComponentMarks A X hs hl s)
    (uv : Bool) (d parity : ℕ) :
    ∃ E : Finset (Sym2 V),E.card≤2*s*K ∧
      ∀ b : Sym2 V→Bool, (∀ e∈E,b e=false)→X∈cappedRowStates (fullExposedEdges A hs b) uv d parity→
        t∈frozenOneSeedCover (fullExposedEdges A hs b) s (2*s*K) uv d parity X := by
  classical
  let N := rowXorNeighbors A X
  let a := (t ⟨0,hS⟩).1
  let S : Finset V := {a}
  let marks := List.ofFn (fun i=>(t i).1) ++ List.ofFn (fun i=>(t i).2)
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp ht).2
  have ha : rowExclusive X a := (hj _).1
  have hₐ : rowXorComp A X hs hl a=j := (hj _).2.2.1
  have hMark (x : V) (hx : x∈marks) :
      ∃ k≤K,∃ w : List V, IsHostWalkFrom N k x w ∧ w.Nodup ∧ w.getLastD x∈S := by
    have he : rowXorComp A X hs hl x=rowXorComp A X hs hl a := by
      rw [hₐ]
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact (hj i).2.2.1
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact (hj i).2.2.2
    obtain ⟨k,hK,w,hW,hn,he⟩ := no_long_walk_gives_short_path _ (rowXorNeighbors_symm A X hs)
      (rowXorNeighbors_loopless A X hl) K hNo x a he
    exact ⟨k,hK,w,hW,hn,by exact Finset.mem_singleton.mpr he⟩
  obtain ⟨ks,hL,hK,ps,hPS,hCov⟩ := marks_covered_by_forest N (rowXorNeighbors_symm A X hs) marks K S hMark
  have hML : marks.length=2*s := by simp [marks]; omega
  rw [hML] at hL hK
  have hTip : ∀ z∈forestTouched S ps,rowExclusive X z :=
    forestTouched_valid_vertices _ _ (fun a b _ h=>(mem_rowXorNeighbors A X a b).mp h |>.2.1)
      S (by intro x h; have h' : x=a := Finset.mem_singleton.mp h; exact h'.symm ▸ ha) ks ps hPS
  refine ⟨forestFreezeEdges ps,(forestFreezeEdges_card_le _ ks S ps hPS).trans hK,?_⟩
  intro b hMask hX
  let F := fullExposedEdges A hs b
  have hP : ps∈forestAttachmentRoster (frozenNeighborhood F) ks S :=
    retained_forest_exposed_of_sub A hs b N (fun x y h=>(mem_rowXorNeighbors A X x y |>.mp h).2.2)
      ks S ps hPS hMask
  obtain ⟨c,hc,hPin⟩ := actual_forest_to_alternating_pin F uv d parity S ps X hX hTip
    (fun x hx=>Bool.noConfusion ((hl x).symm.trans (Finset.mem_filter.mp hx).2.1))
  unfold frozenOneSeedCover
  refine Finset.mem_biUnion.mpr ⟨(S,ks,ps,c),Finset.mem_filter.mpr
    ⟨(mem_combinedForestRoster F s (2*s*K) S ks ps c).mpr ⟨by simpa [S] using! hS,hL,hK,hP,hc⟩,by simp [S]⟩,?_⟩
  change t∈(if X∈cappedPinnedRows F uv d parity (forestPins S ps c) then _ else _)
  simp only [ite_eq_left hPin,pairedMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  intro i
  exact ⟨hCov _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))),
    hCov _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))⟩


theorem frozenOneSeedCover_card_le_forest_sum
    (F : Finset (Sym2 V)) (s K : ℕ) (uv : Bool) (d parity : ℕ) (X : RowState V) :
    (frozenOneSeedCover F s K uv d parity X).card ≤
      ∑ P∈(combinedForestRoster F s K).filter (fun P=>P.1.card=1),
        if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then (forestTouched P.1 P.2.2.1).card^(2*s) else 0 := by
  classical
  unfold frozenOneSeedCover
  exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl (fun P _=>by
    split <;> simp [pairedMarks_card]))

theorem combinedForest_single_seed_weight_le (F : Finset (Sym2 V)) (s K : ℕ) (hs : 0<s)
    (f : Finset V×List ℕ×List (List V)×(V→Bool)→ℝ) (h : ∀ a,0≤f a) :
    (∑ a∈(combinedForestRoster F s K).filter (fun a=>a.1.card=1),f a)≤
      ∑ L∈Finset.range (K+1),
        ∑ S∈(Finset.univ : Finset V).powersetCard 1,∑ ks∈lengthCompositions (2*s) L,
          ∑ ps∈forestAttachmentRoster (frozenNeighborhood F) ks S,
            ∑ c∈forestColourRoster (frozenNeighborhood F) S ps,f (S,ks,ps,c) := by
  classical
  let g (a : Finset V×List ℕ×List (List V)×(V→Bool)) := if a.1.card=1 then f a else 0
  have hG (a : Finset V×List ℕ×List (List V)×(V→Bool)) : 0≤g a := by unfold g; split; exact h a; norm_num
  rw [Finset.sum_filter]
  refine (combinedForest_weight_le F s K g hG).trans ?_
  let Q (i L : ℕ) := ∑ S∈(Finset.univ : Finset V).powersetCard i,∑ ks∈lengthCompositions (2*s) L,
          ∑ ps∈forestAttachmentRoster (frozenNeighborhood F) ks S,
            ∑ c∈forestColourRoster (frozenNeighborhood F) S ps,f (S,ks,ps,c)
  have he (i L : ℕ) :
     (∑ S∈(Finset.univ : Finset V).powersetCard i,∑ ks∈lengthCompositions (2*s) L,
          ∑ ps∈forestAttachmentRoster (frozenNeighborhood F) ks S,
            ∑ c∈forestColourRoster (frozenNeighborhood F) S ps,g (S,ks,ps,c))=
       if i=1 then Q i L else 0 := by
    by_cases hI : i=1
    · simp only [hI,ite_true,Q]
      apply Finset.sum_congr rfl
      intro S hS
      simp [g,(Finset.mem_powersetCard.mp hS).2]
    · simp only [ite_eq_right hI]
      apply Finset.sum_eq_zero
      intro S hS
      simp [g,(Finset.mem_powersetCard.mp hS).2,hI]
  simp_rw [he]
  rw [Finset.sum_eq_single 1]
  · simp [Q]
  · intro i _ hi
    simp [hi]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

noncomputable def singleSeedMomentConst (s : ℕ) : ℝ :=
  (13/5:ℝ)*(∑' L : ℕ,forestProfile 1 (2*s) (2*s) L)

theorem singleSeedMomentConst_nonneg (s : ℕ) : 0≤singleSeedMomentConst s :=
  mul_nonneg (by norm_num) (forest_profile_tsum_nonneg ..)

theorem actual_frozen_single_seed_cover_moment (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (s K : ℕ) (hs0 : 0<s) (hN : 1≤Fintype.card V) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ X∈cappedRowStates F uv d parity,
      rowWeight F R p uv M X*((frozenOneSeedCover F s K uv d parity X).card:ℝ)) ≤
      ((200*Real.exp 4)*W)*singleSeedMomentConst s*(Real.sqrt (Fintype.card V)) := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let N := frozenNeighborhood F
  let M := exactOutsideFullBudget A sym b Base
  let z := pinActivityCap (Fintype.card V)
  let T := cappedRowStates F uv d parity
  let w := rowWeight F R p uv M
  let C := (200*Real.exp 4)*(∑ X∈T,w X)
  let n := (Fintype.card V:ℝ)
  let key := Finset V×List ℕ×List (List V)×(V→Bool)
  let mass (P : key) :=
    ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s)*
      (∑ X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2),w X)
  have hW (X : RowState V) : 0≤w X := by unfold w rowWeight; positivity
  have hC : 0≤C := by unfold C; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _=>hW x)
  have hMass (P : key) : 0≤mass P := by
    unfold mass
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _=>hW x)
  have hCount (X : RowState V) :
      ((frozenOneSeedCover F s K uv d parity X).card:ℝ)≤
        ∑ P∈(combinedForestRoster F s K).filter (fun P=>P.1.card=1),
          if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
            then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0 := by
    have hh := frozenOneSeedCover_card_le_forest_sum F s K uv d parity X
    have he (P : key) :
        (((if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then (forestTouched P.1 P.2.2.1).card^(2*s) else 0):ℕ):ℝ)=
        if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0 := by split <;> simp
    exact_mod_cast hh
  have hPay (P : key) :
      (∑ X∈T,w X*(if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
        then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0))=mass P := by
    unfold mass cappedPinnedRows T
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases hPin : (forestPins P.1 P.2.2.1 P.2.2.2).1⊆X.1 ∧
        (forestPins P.1 P.2.2.1 P.2.2.2).2⊆X.2
    · simp [hPin,hX,mul_comm]
    · simp [hPin]
  have hForest : (∑ X∈T,w X*((frozenOneSeedCover F s K uv d parity X).card:ℝ))≤
      ∑ P∈(combinedForestRoster F s K).filter (fun P=>P.1.card=1),mass P := by
    calc
      _ ≤ ∑ X∈T,w X*(∑ P∈(combinedForestRoster F s K).filter (fun P=>P.1.card=1),
          if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
            then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0) :=
        Finset.sum_le_sum fun X _=>mul_le_mul_of_nonneg_left (hCount X) (hW X)
      _ = _ := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hPay]
  have hn' : (1:ℝ)≤Fintype.card V := by exact_mod_cast hN
  have hn : 0<n := zero_lt_one.trans_le hn'
  have hzEq : 2*n*z=(13/5:ℝ)*Real.sqrt n := by
    have hh := Real.sq_sqrt hn.le
    unfold z pinActivityCap
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn),n]
    nlinarith [hh]

  refine hForest.trans ((combinedForest_single_seed_weight_le F s K hs0 mass hMass).trans ?_)
  let wL := fun L => forestProfile 1 (2*s) (2*s) L
  have hSum : ∀ L : ℕ,
      (∑ S∈(Finset.univ : Finset V).powersetCard 1,∑ ks∈lengthCompositions (2*s) L,
         ∑ ps∈forestAttachmentRoster N ks S,∑ c∈forestColourRoster N S ps,mass (S,ks,ps,c)) ≤ C*(2*n*z)*wL L := by
    intro L
    have h := actual_marked_forest_mass A sym b Base p d parity r uv hData hParity hZ hdLo hdHi hD
      hRoom hRoom' 1 (2*s) L (2*s)
    dsimp only at h
    exact h.trans_eq (by unfold C T w z n F R M wL forestProfile; ring)
  refine (Finset.sum_le_sum (fun L _=>hSum L)).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((marked_forest_profile_summable 1 (2*s) (2*s)).sum_le_tsum _
    (fun L _=>forestProfile_nonneg _ _ _ _)) (mul_nonneg hC (by unfold z pinActivityCap; positivity))).trans_eq ?_
  rw [hzEq]
  unfold singleSeedMomentConst C T w n F R M
  ring

set_option maxHeartbeats 1600000 in
theorem row_single_seed_mask_average {G : Type*} [Fintype G]
    (A : G → V → V → Bool) (X : G → RowState V)
    (hSym : ∀ g x y,A g x y=A g y x) (hLoop : ∀ g x,A g x x=false)
    (s K d parity : ℕ) (hs : 0<s) (uv : G → Bool)
    (hNo : ∀ g x w,IsHostWalkFrom (rowXorNeighbors (A g) (X g)) (K+1) x w → ¬w.Nodup)
    (weight : G → ℝ) (hW : ∀ g,0≤weight g)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : ((2*s*K:ℕ):ℝ)*q+ε≤1/2)
    (good : G → (Sym2 V → Bool) → Bool)
    (hGood : ∀ g,weightedTest (maskWeight q) (fun b=> !(good g b))≤ε)
    (hCap : ∀ g b,good g b=true → 
      X g∈cappedRowStates (fullExposedEdges (A g) (hSym g) b) (uv g) d parity) :
    (∑ g,weight g*
      ((rowSameComponentMarks (A g) (X g) (hSym g) (hLoop g) s).card:ℝ)) ≤
      2*(∑ g,weight g*(∑ b : Sym2 V → Bool,maskWeight q b*
        (if good g b then ((frozenOneSeedCover (fullExposedEdges (A g) (hSym g) b)
          s (2*s*K) (uv g) d parity (X g)).card:ℝ) else 0))) := by
  classical
  let orig (g : G) := rowSameComponentMarks (A g) (X g) (hSym g) (hLoop g) s
  let cover (g : G) (b : Sym2 V → Bool) :=
    if good g b then frozenOneSeedCover (fullExposedEdges (A g) (hSym g) b)
      s (2*s*K) (uv g) d parity (X g) else ∅
  have hWitness (g : G) (t : Fin s → V×V) (hT : t∈orig g) := actual_row_single_seed_mask_witness
    (A g) (X g) (hSym g) (hLoop g) s K hs (hNo g) t hT (uv g) d parity
  let edges (g : G) (t : Fin s → V×V) :=
    if h : t∈orig g then Classical.choose (hWitness g t h) else ∅
  have hSpec (g : G) (t : Fin s → V×V) (hT : t∈orig g) :
      (edges g t).card≤2*s*K ∧
      ∀ b, (∀ e∈edges g t,b e=false) → good g b=true → t∈cover g b := by
    rw [show edges g t=Classical.choose (hWitness g t hT) by simp [edges,hT]]
    obtain ⟨hc,h⟩ := Classical.choose_spec (hWitness g t hT)
    exact ⟨hc,fun b he hG=>by simpa [cover,hG] using h b he (hCap g b hG)⟩
  have h := retained_roster_card_expectation weight hW orig cover good q ε hq hq' hGood edges
    (fun g t ht=> (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast (hSpec g t ht).1) hq) _).trans hSmall)
    (fun g t ht b hG he=>(hSpec g t ht).2 b he hG)
  apply h.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  unfold cover
  cases h : good g b <;> simp

end JSP960.BookPrivateCavity.SameM
