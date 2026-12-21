module

public import CriticalQueryActualExactCandidate
@[expose] public section

/-! The common-update lift really uses the physical row-conditioned law.
Its "given the next offspring count" update is the uniform fresh-neighbor
slice, even though the unconditional row distribution is hypergeometric. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def countedChildSlice (P : FiniteLaw (Finset V)) : FiniteLaw (Fin (Fintype.card V+1)×Finset V) :=
  mapLaw P (fun S=>(⟨S.card,(card_le_univ S).trans_lt (Nat.lt_succ_self _)⟩,S))

theorem true_child_count_fiber_update (U B : Finset V) (k : ℕ) (m : Fin (Fintype.card V+1))
    (hk : k≤U.card) (hBU : B⊆U) (hmB : m.val≤B.card) (hmk : m.val≤k)
    (hR : k-m.val≤(U\B).card) (z0 : Finset V) :
    fiberUpdate (countedChildSlice (trueReadSubset U k hk B)) z0 m=
      retainedSliceLaw B m.val hmB := by
  classical
  let P := trueReadSubset U k hk B
  let J := countedChildSlice P
  let w : ℝ := (((B.powersetCard m.val).card:ℝ)*(((U\B).powersetCard (k-m.val)).card:ℝ)/(U.powersetCard k).card)
  have hw : 0<w := by
    have hA : 0<(B.powersetCard m.val).card := by rw [card_powersetCard]; exact Nat.choose_pos hmB
    have hB : 0<((U\B).powersetCard (k-m.val)).card := by rw [card_powersetCard]; exact Nat.choose_pos hR
    have hC : 0<(U.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos hk
    dsimp [w]
    positivity
  have hF (q : Finset V→ℝ) :
      pathMean J (fun z=>if z.1=m then q z.2 else 0)=
        w*pathMean (retainedSliceLaw B m.val hmB) q := by
    unfold J countedChildSlice
    rw [pathMean_mapLaw]
    have he : (fun q' : Finset V =>
        (fun z : Fin (Fintype.card V+1)×Finset V=>if z.1=m then q z.2 else 0)
        (⟨q'.card,(card_le_univ q').trans_lt (Nat.lt_succ_self _)⟩,q'))=
        (fun q' : Finset V=>if q'.card=m.val then q q' else 0) := by
      funext q'
      change (if (⟨q'.card,(card_le_univ q').trans_lt (Nat.lt_succ_self _)⟩ : Fin (Fintype.card V+1))=m
        then q q' else 0)=(if q'.card=m.val then q q' else 0)
      rw [if_congr (⟨fun e=>congrArg Fin.val e,Fin.ext⟩) rfl rfl]
    change pathMean P (fun q' => (fun z : Fin (Fintype.card V+1)×Finset V=>if z.1=m then q z.2 else 0)
        (⟨q'.card,(card_le_univ q').trans_lt (Nat.lt_succ_self _)⟩,q'))=_
    rw [he]
    exact true_read_exact_count_factor U B k m.val hk hBU hmB hmk hR q
  have hMass : (mapLaw J Prod.fst).mass m=w := by
    have ht := hF (fun _=>1)
    have he : pathMean (retainedSliceLaw B m.val hmB) (fun _=>1)=1 := by
      simp only [pathMean,mul_one,FiniteLaw.total]
    rw [he,mul_one] at ht
    change (∑ z,if z.1=m then J.mass z else 0)=w
    simpa only [pathMean,mul_ite,mul_one,mul_zero] using ht
  apply finite_law_eq_of_path_means
  intro q
  have hx := hF q
  have he : pathMean J (fun z=>if z.1=m then q z.2 else 0)=
      (mapLaw J Prod.fst).mass m*pathMean (fiberUpdate J z0 m) q := by
    calc
      _=pathMean (join (mapLaw J Prod.fst) (fiberUpdate J z0))
          (fun z=>if z.1=m then q z.2 else 0) := by rw [join_fiberUpdate]
      _=_ := by
        rw [pathMean_join_exact,sum_eq_single m]
        · simp [pathMean]
        · intro a _ ha
          simp [pathMean,ha]
        · simp
  rw [he,hMass] at hx
  exact mul_left_cancel₀ hw.ne' hx

#print axioms true_child_count_fiber_update
end
end JSP960.CriticalQuery.FixedSample
