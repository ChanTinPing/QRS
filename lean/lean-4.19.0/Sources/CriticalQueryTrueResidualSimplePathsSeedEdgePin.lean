module

public import CriticalQueryTrueResidualSimplePathsSeedTerminal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def residualSimpleSeedEdgeHit (x z : V) (e : Sym2 V) (q : V×V) : Prop :=
  s(z,q.1)=e ∨ s(q.1,q.2)=e ∨ s(q.2,x)=e

theorem residual_simple_seed_edge_pin (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (B : ℕ)
    (hBx : ∀ a,a≠x → (hostHits G a (neighbors G x)).card≤B)
    (hBz : ∀ a,a≠z → (hostHits G a (neighbors G z)).card≤B)
    (ℓ r : V) :
    ((residualSimpleThreeSeedRoster G x z).filter (residualSimpleSeedEdgeHit x z s(ℓ,r))).card≤4*B+2 := by
  let Q := residualSimpleThreeSeedRoster G x z
  let F := fun v=>Q.filter (fun q=>q.1=v)
  let S := fun v=>Q.filter (fun q=>q.2=v)
  let M : Finset (V×V) := {(ℓ,r),(r,ℓ)}
  have hSub : (Q.filter (residualSimpleSeedEdgeHit x z s(ℓ,r)))⊆
      (((F ℓ∪F r)∪(S ℓ∪S r))∪M) := by
    intro q h
    obtain ⟨hQ,h⟩:=mem_filter.mp h
    simp only [mem_union,mem_filter,F,S]
    rcases h with h|h|h
    · rcases Sym2.eq_iff.mp h with ⟨_,ha⟩|⟨_,ha⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hQ,ha⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hQ,ha⟩))
    · rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact Or.inr (by rcases q with ⟨u,v⟩; simp_all [M])
      · exact Or.inr (by rcases q with ⟨u,v⟩; simp_all [M])
    · rcases Sym2.eq_iff.mp h with ⟨ha,_⟩|⟨ha,_⟩
      · exact Or.inl (Or.inr (Or.inl ⟨hQ,ha⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hQ,ha⟩))
  have hf₁ : (F ℓ).card≤B := residual_simple_seed_first_pin G x z ℓ B hBx
  have hf₂ : (F r).card≤B := residual_simple_seed_first_pin G x z r B hBx
  have hs₁ : (S ℓ).card≤B := residual_simple_seed_second_pin G x z ℓ B hBz
  have hs₂ : (S r).card≤B := residual_simple_seed_second_pin G x z r B hBz
  have hm : M.card≤2 := by unfold M; exact (card_insert_le _ _).trans (by simp)
  have hF := card_union_le (F ℓ) (F r)
  have hS := card_union_le (S ℓ) (S r)
  have hFS := card_union_le (F ℓ∪F r) (S ℓ∪S r)
  have hAll := card_union_le ((F ℓ∪F r)∪(S ℓ∪S r)) M
  exact (card_le_card hSub).trans (by omega)

theorem residual_simple_seed_bad_resources (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (B : ℕ)
    (hBx : ∀ a,a≠x → (hostHits G a (neighbors G x)).card≤B)
    (hBz : ∀ a,a≠z → (hostHits G a (neighbors G z)).card≤B)
    (U : Finset (Sym2 V)) :
    ((residualSimpleThreeSeedRoster G x z).filter
      (fun q=>∃ e∈U,residualSimpleSeedEdgeHit x z e q)).card≤(4*B+2)*U.card := by
  let Q := residualSimpleThreeSeedRoster G x z
  let F := fun e:Sym2 V=>Q.filter (residualSimpleSeedEdgeHit x z e)
  have hp (e : Sym2 V) : (F e).card≤4*B+2 := by
    induction e using Sym2.ind with
    | mk l r => exact residual_simple_seed_edge_pin G x z B hBx hBz l r
  have he : (Q.filter (fun q=>∃ e∈U,residualSimpleSeedEdgeHit x z e q))=U.biUnion F := by
    ext q
    simp only [mem_filter,mem_biUnion,F]
    constructor
    · rintro ⟨h,e,he,hE⟩
      exact ⟨e,he,h,hE⟩
    · rintro ⟨e,he,h,hE⟩
      exact ⟨h,e,he,hE⟩
  rw [he]
  refine card_biUnion_le.trans ((sum_le_sum (fun e _=>hp e)).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

end
end JSP960.CriticalQuery.FixedSample

