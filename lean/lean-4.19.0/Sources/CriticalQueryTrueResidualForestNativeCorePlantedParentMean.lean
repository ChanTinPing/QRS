module

public import CriticalQueryTrueResidualForestNativeCorePlantedParentSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedCursor (K : Finset V) (k : ℕ) (hk : k≤((univ : Finset V)\K).card) : CanonicalCursor V :=
  ⟨forestPlantedFIFOState univ K.toList,k,by simpa [forestPlantedFIFOState] using hk⟩

theorem forest_planted_fifo_parent_mean_le_reach (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (k : ℕ) (hk : k≤((univ : Finset V)\K).card)
    (f : V→ℝ) (hf : ∀ x,0≤f x) (n : ℕ) :
    let T := forestPlantedCursor K k hk
    pathMean (pathLaw (trueComponentKernel G T) [] n) (fun w=>
      ∑ z∈(canonicalHistory G T (finalHistory n [] w)).state.processed,f z)≤
    sliceMean (univ\K) k (fun X=>∑ z : V,if forestSeedReachable G (K∪X) K z then f z else 0) := by
  classical
  let T := forestPlantedCursor K k hk
  let P := retainedSliceLaw T.state.unseen T.quota T.valid
  let cost := fun w : Path (Arrival (V:=V)) n=>
    ∑ z∈(canonicalHistory G T (finalHistory n [] w)).state.processed,f z
  have hP : P=retainedSliceLaw (univ\K) k hk := by
    unfold P T forestPlantedCursor
    simp [forestPlantedFIFOState]
  change pathMean (pathLaw (trueComponentKernel G T) [] n) cost≤_
  rw [←forest_planted_eager_full_law G T n,pathMean_mapLaw]
  change pathMean P (fun X=>cost (forestPlantedEagerTape G T X n))≤_
  rw [hP,pathMean_sliceLaw]
  unfold sliceMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X hX
  let S := K∪X
  have hsub : X⊆univ\K := (mem_powersetCard.mp hX).1
  have hcard : X.card=k := (mem_powersetCard.mp hX).2
  have hU : T.state.unseen=univ\K := by simp [T,forestPlantedCursor,forestPlantedFIFOState]
  have hSX : S∩T.state.unseen=X := by
    rw [hU]
    ext v
    have h (hX : v∈X) : v∉K := (mem_sdiff.mp (hsub hX)).2
    simp only [S,mem_inter,mem_union,mem_sdiff,mem_univ,true_and]
    constructor <;> tauto
  have hq : T.quota=(S∩T.state.unseen).card := by rw [hSX,hcard]; rfl
  have hI : liveInvariant G S T.state := forest_planted_fifo_start G univ S K.toList
    (nodup_toList _) (by simp [S,subset_union_left]) (subset_univ _)
  obtain ⟨⟨ys,hys,hNo,hLen⟩,_,_⟩ := forest_planted_eager_legal_run G T S hI hq f n
  have hTape : forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n :=
    forest_planted_eager_unseen G T X S (by rw [hSX,hU,inter_eq_left.mpr hsub]) n
  let F := (canonicalHistory G T (finalHistory n [] (forestPlantedEagerTape G T S n))).state
  have hR := (forest_seeded_fifo_reachability G univ S K.toList
    (by simp [S,subset_union_left]) hys hNo).1
  change cost (forestPlantedEagerTape G T X n)≤_
  rw [hTape]
  change (∑ z∈F.processed,f z)≤_
  rw [←sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _=>hf z)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, by simpa [S] using hR z (mem_union_left _ hz)⟩

theorem forest_planted_fifo_averaged_parent_charge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (n : ℕ) :
    pathMean P (fun ω=>
      let T := forestPlantedCursor (K ω) (k ω) (hk ω)
      pathMean (pathLaw (trueComponentKernel G T) [] n) (fun w=>
        ∑ z∈(canonicalHistory G T (finalHistory n [] w)).state.processed,f z))≤
        4*R*(∑ x : V,f x)/(1-nu) := by
  refine le_trans ?_ (forest_seeded_averaged_occupation P G K k hk q lam nu R hq hRates
    hRoot hlam hν hν₁ hR φ f hφ hev hf)
  unfold pathMean
  refine sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left ?_ (P.nonneg ω)
  exact forest_planted_fifo_parent_mean_le_reach G (K ω) (k ω) (hk ω) f hf n

#print axioms forest_planted_fifo_averaged_parent_charge
#print axioms forest_planted_fifo_parent_mean_le_reach
end
end JSP960.CriticalQuery.FixedSample
