module

public import CriticalQueryFrozenCausalMarkLabels
public import CriticalQueryDelayedRawJoint
@[expose] public section

/-! The number of recent raw marks is not assumed Poisson. A causal
one-step probability cap suffices for the union bound on a recent
window of the frozen physical replay. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype C] [Fintype X] [Fintype A]

def constantTrace (v : A) : (n : ℕ)→Path A n
  | 0 => PUnit.unit
  | n+1 => (v,constantTrace v n)

omit [Fintype C] in
theorem frozen_raw_recent_union [DecidableEq A]
    (M : List (C×X)→C→FiniteLaw X)
    (gen : List (C×X)→C→X→A) (raw : List (C×X)→C→FiniteLaw A)
    (a0 : A) (β : ℝ)
    (hβ : ∀ h c,probability (raw h c) (fun a=>a≠a0)≤β)
    (n : ℕ) (h : List (C×(X×A))) (c : Path C n) :
    probability (fixedCountExplicitUpdates (fixedCountCausalMarkKernel M
      (fixedCountMaximalRawAttachment M gen raw a0)) n h c)
      (fun p=>mapPath Prod.snd n p≠constantTrace a0 n)≤(n:ℝ)*β := by
  classical
  induction n generalizing h with
  | zero =>
    have hf : (fun p : Path (X×A) 0=>mapPath Prod.snd 0 p≠constantTrace a0 0) =
        (fun _=>False) := by
      funext p
      apply propext
      cases p
      simp [mapPath,constantTrace]
      rfl
    rw [hf]
    simp [probability]
  | succ n ih =>
    let M' := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M gen raw a0)
    let P := M' h c.1
    let Q := fun z=>fixedCountExplicitUpdates M' n ((c.1,z)::h) c.2
    have hSubset (w : (X×A)×Path (X×A) n) :
        mapPath Prod.snd (n+1) w≠constantTrace a0 (n+1)→
          w.1.2≠a0 ∨ mapPath Prod.snd n w.2≠constantTrace a0 n := by
      intro hw
      by_contra hn
      have hL : w.1.2=a0 := of_not_not (fun e=>hn (Or.inl e))
      have hR : mapPath Prod.snd n w.2=constantTrace a0 n := of_not_not (fun e=>hn (Or.inr e))
      apply hw
      change (w.1.2,mapPath Prod.snd n w.2)=(a0,constantTrace a0 n)
      rw [hL,hR]
    change probability (join P Q) _≤_
    apply ((probability_mono (join P Q) _ _ hSubset).trans (probability_union_le _ _ _)).trans
    have hHead : probability (join P Q) (fun w=>w.1.2≠a0)≤β := by
      have he : (fun w : (X×A)×Path (X×A) n=>w.1.2≠a0)=
          (fun w=> ((Prod.snd ∘ Prod.fst) w)≠a0) := rfl
      rw [he,←probability_push_iff (join P Q) (Prod.snd ∘ Prod.fst) (fun a : A=>a≠a0),←map_comp_law]
      have hP : mapLaw (join P Q) Prod.fst=P := by
        apply eqLaw_of_mass
        funext z
        rw [fst_map_mass]
        change (∑ x,P.mass z*(Q z).mass x)=P.mass z
        rw [←mul_sum,(Q z).total,mul_one]
      rw [hP]
      change probability (mapLaw (M' h c.1) Prod.snd) (fun a=>a≠a0)≤β
      rw [fixed_count_step_raw_mark_marginal]
      exact hβ _ _
    have hTail : probability (join P Q) (fun w=>mapPath Prod.snd n w.2≠constantTrace a0 n)≤(n:ℝ)*β := by
      rw [probability_join]
      exact (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (ih ((c.1,z)::h) c.2) (P.nonneg z))).trans_eq
        (by rw [←sum_mul,P.total,one_mul])
    have hb := add_le_add hHead hTail
    exact hb.trans_eq (by push_cast; ring)

#print axioms frozen_raw_recent_union
end
end JSP960.CriticalQuery.Predictable
