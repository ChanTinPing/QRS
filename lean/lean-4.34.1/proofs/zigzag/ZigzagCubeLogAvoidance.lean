module

public import ZigzagLocalHazard
@[expose] public section

/-! Summing the local second-order expansion over the actual ordered hazards. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X] [LinearOrder I]

def cubeEarlierNeighbors (support : I → Finset X) (T : Finset I) (i : I) : Finset I :=
  (cubePredecessors T i).filter (fun j => ¬ Disjoint (support j) (support i))

def cubeEarlierNonneighbors (support : I → Finset X) (T : Finset I) (i : I) : Finset I :=
  (cubePredecessors T i).filter (fun j => Disjoint (support j) (support i))

omit [DecidableEq X] in
theorem cubePredecessors_mem {T : Finset I} {i j : I} (h : j ∈ cubePredecessors T i) :
    j ∈ T ∧ i ≠ j :=
  ⟨(mem_filter.mp h).1,(ne_of_lt (mem_filter.mp h).2).symm⟩

/-- The finite logarithmic expansion with separate ordered connected
triple charges and one factor of the maximum marginal on the repeat term. -/
theorem cubeLog_avoidance_error (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (sub : ∀ i, support i ⊆ B)
    (T : Finset I) (nonempty : ∀ i ∈ T, (support i).Nonempty)
    (pmax : ℝ) (small : pmax ≤ 1/2) (maximal : ∀ i ∈ T, cubeMarginal B odds support i ≤ pmax)
    (row : ∀ i ∈ T, (∑ j ∈ cubeEarlierNeighbors support T i, cubeMarginal B odds support j) ≤ 1/2) :
    let m := cubeMarginal B odds support
    let pair := cubePairMass B odds support
    let triple := cubeTripleMass B odds support
    let J := cubeEarlierNeighbors support T
    let N := cubeEarlierNonneighbors support T
    |Real.log (oddsProbability B odds (cubeAvoid support T)) + (∑ i ∈ T, m i) -
        ∑ i ∈ T, ∑ j ∈ J i, (pair i j-m i*m j)| ≤
      ∑ i ∈ T, (6*(∑ j ∈ J i, ∑ k ∈ @Finset.erase I (Classical.decEq I) (J i) j, triple i j k) +
        2*(∑ j ∈ J i, ∑ k ∈ (N i).filter (fun k => ¬ Disjoint (support k) (support j)), triple i j k) +
        2*pmax*(∑ j ∈ J i, pair i j) + 2*(m i)^2) := by
  intro m pair triple J N
  rw [oddsProbability_avoid_product B odds nn support T nonempty]
  have hb (i : I) := cubeHazard_bounds B odds nn support T nonempty i
  refine log_tagged_avoidance_error T _ m _ _ (fun i _ => (hb i).1)
    (fun i hi => (hb i).2.trans ((maximal i hi).trans small)) (fun i _ => (hb i).2) (fun i hi => ?_)
  have Jsub : J i ⊆ T := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
  have Nsub : N i ⊆ T := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
  let _ : DecidableEq I := Classical.decEq I
  have eq : N i ∪ J i = cubePredecessors T i := by
    ext j
    simp only [N,J,cubeEarlierNeighbors,cubeEarlierNonneighbors,mem_union,mem_filter]
    tauto
  have e : cubeCond B odds (cubeAvoid support (N i ∪ J i)) (fun S => support i ⊆ S) =
      cubeHazard B odds support T i := by
    rw [eq,cubeCond,cubeHazard,oddsProbability_congr B odds (P:=fun S =>
      cubeAvoid support (cubePredecessors T i) S ∧ support i ⊆ S) (fun _ _ => and_comm)]
  rw [← e]
  have local_bound := cubeLocal_hazard_error B odds nn support sub (N i) (J i) i (fun j hj => (mem_filter.mp hj).2)
    (fun j hj => nonempty j (Nsub hj)) pmax (fun j hj => maximal j (Jsub hj)) (row i hi)
  exact local_bound

end Response.Zigzag.Replica.FibreRepair
