module

public import CriticalQueryTrueResidualForestChordPairReplace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_actual_hom_cleaning_alias_upper (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (bnd L R : ℕ) (hc : c.maxWidth≤bnd)
    (F : Finset (ForestPosition (ForestTop c)×ForestPosition (ForestTop c)))
    (tag : ForestPosition (ForestTop c)×ForestPosition (ForestTop c)) (hTag : tag∈F)
    (rev : Bool) (z : ForestPosition (ForestTop c))
    (hz : z∈forestTemplateNeighbors (ForestTop c) (if rev then tag.1 else tag.2))
    (hFar : let M := forestChordEndpointSet (ForestTop c) F
      ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i R)
    (hR : 1+8*F.card*L≤R)
    (hDistinct : ∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t)
    (p atom D : ℝ) (hp : 0≤p) (ha : 0≤atom) (hD : 0<D) (hH : 0<(H.card:ℝ))
    (hPos : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hBranch : ∀ t,t.maxWidth≤bnd+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hAtom : ∀ y∈H,forestMarkProb H G (ForestTop c) none z y≤atom)
    (hEdge : let μ := fun k=>forestMarkProb H G (ForestTop c) none k
      ∀ x∈F,x≠tag → (∑ y∈H,∑ z∈H,μ x.1 y*μ x.2 z*forestAdjMatrix G y z)≤p) :
    forestHomTestMass H G (ForestTop c) (fun g=>forestChordContamination G (ForestTop c) F g tag z rev) ≤
      (1+2*(H.card:ℝ)*(4352*ω)^L)^(4*F.card)*(atom*p^(F.card-1)) := by
  classical
  let t := ForestTop c
  let V := ForestPosition t
  let M := forestChordEndpointSet t F
  let J := F.toList
  let i := fun (e : V×V)=>if e=tag ∧ rev=true then e.2 else e.1
  let j := fun (e : V×V)=>if e=tag ∧ rev=true then e.1 else e.2
  let b := j tag
  let N := insert z (M.erase b)
  let j' := Function.update j tag z
  have hz' : z∈forestTemplateNeighbors t b := by
    cases rev <;> simpa [b,j] using hz
  have hTag' : tag∈J := mem_toList.mpr hTag
  have hSlot (e : V×V) (s : Bool) :
      forestPairSlots i j e s=forestPairSlots Prod.fst Prod.snd e (if e=tag ∧ rev=true then !s else s) := by
    cases s <;> by_cases hh : e=tag ∧ rev=true <;> simp [forestPairSlots,i,j,hh]
  have hM : ∀ e∈J,∀ s,forestPairSlots i j e s∈M := by
    intro e he s
    have he' : e∈F := mem_toList.mp he
    rw [hSlot]
    have hBase (r : Bool) : forestPairSlots Prod.fst Prod.snd e r∈M := by
      cases r
      · exact mem_union_left _ (mem_image_of_mem _ he')
      · exact mem_union_right _ (mem_image_of_mem _ he')
    exact hBase _
  have hInj : ∀ x∈J,∀ s,∀ y∈J,∀ t,(x,s)≠(y,t) →
      forestPairSlots i j x s≠forestPairSlots i j y t := by
    intro x hx s y hy r hn
    rw [hSlot,hSlot]
    apply hDistinct x (mem_toList.mp hx) _ y (mem_toList.mp hy) _
    intro he
    have hxy : x=y := congrArg Prod.fst he
    subst y
    have hh := congrArg Prod.snd he
    have hsr : s=r := by
      by_cases hcond : x=tag ∧ rev=true
      · simp only [hcond,if_true] at hh
        cases s <;> cases r <;> simp_all
      · simpa [hcond] using hh
    exact hn (congrArg (fun q : Bool=>(x,q)) hsr)
  have hb : b∈M := hM tag hTag' true
  have hBZ : b≠z := by
    intro h
    subst z
    have hAdj := (mem_filter.mp hz').2
    have he := (forest_pos_adj_iff_parent t b b).mp hAdj
    rcases he with he|he <;> have hh := (forest_pos_parent_is_edge t b b he).2 <;> omega
  have hzM : z∉M := by
    intro hzM
    have hNear : z∈forestStepBall (forestTemplateNeighbors t) b 1 := mem_biUnion.mpr
      ⟨b,mem_singleton_self _,mem_insert_of_mem hz'⟩
    exact hFar b hb z hzM hBZ (forest_step_ball_mono _ _ _ _ (by omega) hNear)
  obtain ⟨hCard,hSlots,hDistinct'⟩:=forest_pair_replace_one_slot J tag hTag' i j M z hM hzM hInj
  have hMC : M.card≤2*F.card := by
    unfold M forestChordEndpointSet
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)
  have hNC : N.card≤2*F.card := hCard.trans hMC
  have hRN : 1+4*N.card*L≤R := by
    have he : 4*N.card≤8*F.card := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right L he) 1).trans hR
  have hEdge' : ∀ x∈J,x≠tag → (∑ y∈H,∑ z∈H,
      forestMarkProb H G t none (i x) y*forestMarkProb H G t none (j' x) z*forestAdjMatrix G y z)≤p := by
    intro x hx h
    simpa [i,j,j',h,Function.update_of_ne] using hEdge x (mem_toList.mp hx) h
  have hAlias := forest_actual_hom_alias_bound H G c bnd L R hc M N b z hb hz'
    hFar hRN (Subset.rfl) J F.nodup_toList tag hTag' i j' hSlots hDistinct' p atom D hp ha hD hH hPos hav hdeg
      hBranch ω hω hω1 hω' hSmall hSpec
      (fun y hy=>by simpa [j'] using hAtom y hy) hEdge'
  dsimp only at hAlias
  let K := fun e y z=>if e=tag then (if y=z then (1:ℝ) else 0) else forestAdjMatrix G y z
  have he : (fun g=>forestChordContamination G t F g tag z rev) =
      (fun g=>(J.map (fun e=>K e (g (i e)) (g (j' e)))).prod) := by
    funext g
    rw [←List.prod_toFinset _ F.nodup_toList,show J.toFinset=F from toList_toFinset F,
      ←prod_erase_mul _ _ hTag]
    have hProd : (∏ e∈F.erase tag,K e (g (i e)) (g (j' e)))=
        forestChordEdgesTest G t (F.erase tag) g := by
      apply prod_congr rfl
      intro e he
      have h := (mem_erase.mp he).1
      simp [K,i,j,j',h,Function.update_of_ne]
    rw [hProd]
    unfold forestChordContamination
    rw [mul_comm]
    cases rev <;> simp [K,i,j']
  rw [he]
  refine hAlias.trans ?_
  have he' : 0≤2*(H.card:ℝ)*(4352*ω)^L :=
    mul_nonneg (mul_nonneg (by norm_num) hH.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L)
  rw [show J.length=F.card from length_toList F]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
    (mul_nonneg ha (pow_nonneg hp _))
end
end JSP960.CriticalQuery.FixedSample
