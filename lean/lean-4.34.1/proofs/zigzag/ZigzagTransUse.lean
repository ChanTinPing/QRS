module

public import ZigzagTransRealize
@[expose] public section

/-! For a fixed completed placement, selecting a subset of its
internal holes determines the whole compatible slot prescription.
Thus the double count is bounded by the intended weight 2^h. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}
variable {A B : Finset (Claim n)} {R : ℕ}


theorem dictated (h : meets σ A) {i : Claim n} (hi : i ∈ A) :
    move σ i.1.1 = i.2.2.1 ∧ move σ i.1.2 = i.2.2.2 := by
  exact ⟨h (⟨i,hi⟩,true),h (⟨i,hi⟩,false)⟩

theorem hole_mark (a : A ∈ plans H P R) (hv : H ⊆ inside V) (h : meets σ A)
    {i : Claim n} (hi : i ∈ A) : i.1 ∈ internal (rename σ.symm P) ∩ H := by
  obtain ⟨he,hd,hx,hy,_⟩ := permitted a hi
  refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,mem_image_of_mem _ hd,?_⟩,he⟩
  apply Cover.mono_inside _ (end_inside (inside_subset _ (hv he)))
  apply (allows σ _ _).mp
  intro x h'
  obtain ⟨ha,hb⟩ := dictated h hi
  rcases mem_insert.mp h' with h|h
  · rwa [h,ha]
  rwa [mem_singleton.mp h,hb]

theorem unique_mark (hp : P ∈ parts V b k) (a : A ∈ plans H P R) (d : B ∈ plans H P R)
    (h : meets σ A) (g : meets σ B)
    {i j : Claim n} (hi : i ∈ A) (hj : j ∈ B) (e : i.1 = j.1) : i = j := by
  have ai := dictated h hi
  have aj := dictated g hj
  have id : i.2.2 = j.2.2 := Prod.ext (by rw [← ai.1,e,aj.1]) (by rw [← ai.2,e,aj.2])
  refine Prod.ext e (Prod.ext ?_ id)
  by_contra ne
  have pi := permitted a hi
  have pj := permitted d hj
  exact disjoint_left.mp ((mem_filter.mp hp).2.2.2 _ pi.2.1 _ pj.2.1 ne) pi.2.2.1
    (by rw [id]; exact pj.2.2.1)

theorem subset_mark (hp : P ∈ parts V b k) (a : A ∈ plans H P R) (d : B ∈ plans H P R)
    (h : meets σ A) (g : meets σ B)
    (eq : A.image Prod.fst ⊆ B.image Prod.fst) : A ⊆ B := by
  intro i hi
  obtain ⟨j,hj,e⟩ := mem_image.mp (eq (mem_image_of_mem _ hi))
  exact (unique_mark hp d a g h hj hi e) ▸ hj

theorem multiplicity (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (σ : Equiv.Perm V) (R : ℕ) :
    ((plans H P R).filter (meets σ)).card ≤ 2^(internal (rename σ.symm P) ∩ H).card := by
  have sub : ((plans H P R).filter (meets σ)).image (fun A => A.image Prod.fst) ⊆
      (internal (rename σ.symm P) ∩ H).powerset := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    apply mem_powerset.mpr
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact hole_mark h hv h' hi
  have card := card_le_card sub
  rw [card_powerset,card_image_of_injOn] at card
  · exact card
  intro A h B g eq
  obtain ⟨a,h⟩ := mem_filter.mp h
  obtain ⟨d,g⟩ := mem_filter.mp g
  exact Subset.antisymm (subset_mark hp a d h g eq.le) (subset_mark hp d a g h eq.ge)

def good (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (M : ℕ) :=
  univ.filter (fun σ : Equiv.Perm V => admissible H (rename σ.symm P) M)

def weightSum (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (M : ℕ) :=
  ∑ σ ∈ good V P H M, (2:ℝ)^(internal (rename σ.symm P) ∩ H).card

theorem double_count (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (R M : ℕ) :
    ∑ A ∈ plans H P R, (((good V P H M).filter fun σ => meets σ A).card:ℝ) ≤
      weightSum V P H M := by
  have e : ∀ (A : Finset (Claim n)), (((good V P H M).filter fun σ => meets σ A).card:ℝ) =
      ∑ σ ∈ good V P H M, if meets σ A then (1:ℝ) else 0 := by
    intro A
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum
  intro σ _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast multiplicity hp hv σ R
#print axioms double_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
