module

public import Response.Regular.TwinMenus
@[expose] public section

open Finset Equiv Response.ER Response.ER.Warning Response.ER.Balance
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type}

def flipCoin (i : V) (b : Bool) : Perm (V → Bool) :=
  Function.Involutive.toPerm (f:=fun z v =>
    if v = i then Equiv.swap b false (z v) else z v) (by
      intro z
      funext v
      by_cases e : v = i <;> simp [e])

theorem coin_mean [Fintype V] [DecidableEq V] (f : Bool → ℝ) (i : V) :
    mean (fun z : V → Bool => f (z i)) = (f false + f true)/2 := by
  let y := fun z : V → Bool => Equiv.swap false (z i)
  have pick (a : Bool) : ∃ e : Perm (V → Bool), ∀ z, (e z) i = y z a := by
    refine ⟨flipCoin i a,fun z => ?_⟩
    cases t : z i <;> cases a <;> simp [flipCoin,Function.Involutive.toPerm,y,t]
  refine (projection_mean (fun z : V → Bool => z i) f y pick).trans ?_
  simp [mean,Fintype.sum_bool,add_comm]

theorem projected_count [Fintype V] [DecidableEq V] [Fintype C]
    (B : Finset V) (F : V → Bool → C) (j : V → V) (fix : ∀ v ∈ B, j v = v)
    (diff : ∀ v ∈ B, F v false ≠ F v true)
    (A : Finset (V → Bool)) (big : Fintype.card (V → Bool) ≤ 2*A.card)
    (K : Finset (V → C)) (h : ∀ z ∈ A, (fun v => F v (z (j v))) ∈ K) :
    2^B.card ≤ 2*K.card := by
  let φ : (V → Bool) → (V → C) × (↥(Bᶜ) → Bool) :=
    fun z => (fun v => F v (z (j v)),fun v => z v)
  have inj : Function.Injective φ := by
    intro x y e
    funext v
    by_cases b : v ∈ B
    · have eq : F v (x (j v)) = F v (y (j v)) := congrFun (congrArg Prod.fst e) v
      rw [fix _ b] at eq
      cases u : x v <;> cases w : y v <;> simp [u,w,diff v b,(diff v b).symm] at eq ⊢
    · exact congrFun (congrArg Prod.snd e) ⟨v,mem_compl.mpr b⟩
  have count : A.card ≤ (K ×ˢ (univ : Finset (↥(Bᶜ) → Bool))).card :=
    card_le_card_of_injOn φ (fun z hz => mem_product.mpr ⟨h z hz,mem_univ _⟩) inj.injOn
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  rw [Fintype.card_fun,Fintype.card_bool,← card_add_card_compl B,pow_add] at big
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(Bᶜ).card by positivity)
  rw [mul_assoc]
  exact big.trans (Nat.mul_le_mul_left _ count)

end Response.Regular.Twin
