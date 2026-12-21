module

public import ZigzagPosMomBalance
@[expose] public section

/-! A one-sided sparse estimate with the first and second placements
both averaged. The event in the inner sum may depend on both. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n x b k f : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

structure OnResidue (P : Finset (Block n)) (V : Block n) (x b k f : ℕ) : Prop where
  size : V.card = x
  sub : ∀ D ∈ P, D ⊆ V
  dis : (P : Set (Block n)).PairwiseDisjoint id
  cap : ∀ D ∈ P, D.card ≤ b
  top : (topBlocks P b).card = k
  edges : (internal P).card = f

theorem OnResidue.moved (h : OnResidue P V x b k f) (σ : Equiv.Perm V) :
    OnResidue (Slots.rename σ P) V x b k f := by
  refine ⟨h.size,?_,rename_pairwiseDisjoint _ _ _ h.dis,?_,?_,(internal_rename_card _ σ h.dis).trans h.edges⟩
  · intro D hD u hu
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact Slots.stable σ (h.sub A hA hv)
  · intro D hD
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
    rw [card_image_of_injective _ (Slots.move σ).injective]
    exact h.cap A hA
  · rw [topBlocks_rename,rename_card,h.top]

theorem OnResidue.edge_le (h : OnResidue P V x b k f) :
    (f:ℝ) ≤ (x:ℝ)*b := by
  have e : (P.biUnion id) ⊆ V := biUnion_subset.mpr h.sub
  have r : (∑ D ∈ P, D.card) ≤ x := by
    have u := (card_le_card e).trans_eq h.size
    rw [card_biUnion h.dis] at u
    exact u
  rw [← h.edges]
  have u := card_biUnion_le (s:=P) (t:=inside)
  refine (Nat.cast_le.mpr u).trans ?_
  simp only [inside_size,Nat.cast_sum]
  have q (D : Block n) (a : D ∈ P) : (D.card.choose 2:ℝ) ≤ D.card*(b:ℝ) := by
    exact_mod_cast ((Nat.choose_le_pow D.card 2).trans (show D.card^2 ≤ D.card*b by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (h.cap _ a)))
  refine (sum_le_sum q).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) (by positivity)

theorem OnResidue.top_le (h : OnResidue P V x b k f) (hb : 0 < b) : k ≤ x := by
  have sub : topBlocks P b ⊆ P := filter_subset _ _
  have d : ((topBlocks P b : Finset (Block n)) : Set (Block n)).PairwiseDisjoint id :=
    fun i hi j hj ne => h.dis (sub hi) (sub hj) ne
  have e : (topBlocks P b).biUnion id ⊆ V := biUnion_subset.mpr fun D hd => h.sub D (sub hd)
  have u := (card_le_card e).trans_eq h.size
  rw [card_biUnion d] at u
  rw [← h.top]
  refine le_trans ?_ u
  simpa only [sum_const,smul_eq_mul,mul_one,id_eq] using
    (sum_le_sum (s:=topBlocks P b) (f:=fun _ => (1:ℕ)) (g:=fun D => D.card)
      (fun D a => hb.trans_eq (mem_filter.mp a).2.symm))

set_option maxHeartbeats 1100000 in
theorem oriented_window {x k b : ℕ → ℕ} {a η : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (ha : 3/2 < a) (ep : 0 < η) :
    ∀ᶠ i in atTop, ∀ n (V V' : Block n) (P Q : Finset (Block n)) (f L : ℕ),
      OnResidue P V (x i) (b i) (k i) f → OnResidue Q V' (x i) (b i) (k i) f →
      4*b i*L ≤ x i → ∀ (Ω : Equiv.Perm V → Equiv.Perm V' → Prop),
      (∀ σ τ, Ω σ τ → sparseSide V' (Slots.rename σ.symm P) Q (b i) L τ) →
      (∑ σ, ∑ τ ∈ univ.filter (Ω σ),
        orientedCost (Slots.rename σ.symm P) (Slots.rename τ.symm Q)
          V V' (x i) (b i) (k i) f η) ≤ exp (3*η)*((x i).factorial:ℝ)^2 := by
  filter_upwards [peak_geometry h,local_diff_window h hk ha ep,cross_row_window h hk ha ep] with
    i geo diff row n V V' P Q f L p q room Ω near
  let μ := localBase (x i) (V ∩ V').card (b i) f (k i)
  let T := localT (x i) f
  let β := topTilt (x i) (k i) (b i)
  let S (σ : Equiv.Perm V) := localScore (Slots.rename σ.symm P) (V ∩ V') (b i) T β
  let N := ((x i).factorial:ℝ)
  have bound (σ : Equiv.Perm V) (_ : σ ∈ univ) :
      (∑ τ ∈ univ.filter (Ω σ), orientedCost (Slots.rename σ.symm P) (Slots.rename τ.symm Q)
        V V' (x i) (b i) (k i) f η) ≤ exp (μ-S σ)*(exp (2*η)*N) := by
    have u := p.moved σ.symm
    have r := row n V' _ _ f L q.size room q.sub u.cap q.cap u.dis q.dis u.top q.top u.edges q.edges
      p.edge_le (univ.filter (Ω σ)) (fun τ hτ => near σ τ (mem_filter.mp hτ).2)
    unfold orientedCost
    dsimp only
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left r (exp_pos _).le).trans_eq ?_
    unfold S N μ T β
    rw [local_common u.sub,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  have u := local_exp_sum (C:=V ∩ V') inter_subset_left p.sub p.dis p.cap
    (by omega) geo.2.2.1.le p.size p.edges p.top p.edge_le
  refine (sum_le_sum bound).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (u.trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr diff) (by positivity))) (by unfold N; positivity)).trans_eq ?_
  rw [show 3*η = η+2*η by ring,exp_add]
  unfold N
  ring

#print axioms oriented_window

end Response.Zigzag.Replica.FibreRepair
