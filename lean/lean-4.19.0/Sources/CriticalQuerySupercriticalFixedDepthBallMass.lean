module

public import CriticalQuerySupercriticalFixedDepthPathGeometry
public import CriticalQuerySupercriticalOneRoundMeans
@[expose] public section

/-! Population- and veto-free moment bound for the finite reference ball.
Used only at fixed depth; it is not a giant-component tail. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeBoundedPathCode (S : Finset V) (d : ℕ) :=
  Σ j : Fin (d+1), ↥S×(Fin j.val→V)

instance nativeBoundedPathCodeFintype (S : Finset V) (d : ℕ) :
    Fintype (nativeBoundedPathCode S d) := by unfold nativeBoundedPathCode; infer_instance

def nativeBoundedPathLabel {S : Finset V} {d : ℕ} (c : nativeBoundedPathCode S d) :
    Fin (c.1.val+1)→V := Fin.cons c.2.1.val c.2.2

def nativeBoundedPathPairs {S : Finset V} {d : ℕ} (c : nativeBoundedPathCode S d) :
    Finset (Finset V) :=
  univ.image (fun i : Fin c.1.val=>{nativeBoundedPathLabel c i.castSucc,nativeBoundedPathLabel c i.succ})

omit [Fintype V] in
theorem native_path_pairs_card_of_injective {S : Finset V} {d : ℕ} (c : nativeBoundedPathCode S d)
    (hC : Function.Injective (nativeBoundedPathLabel c)) :
    (nativeBoundedPathPairs c).card=c.1.val := by
  let e := nativeBoundedPathLabel c
  have hi : Function.Injective (fun i : Fin c.1.val=>({e i.castSucc,e i.succ}:Finset V)) := by
    intro i j h
    change ({e i.castSucc,e i.succ}:Finset V)={e j.castSucc,e j.succ} at h
    have hx : e i.castSucc=e j.castSucc ∨ e i.castSucc=e j.succ := by
      have hh : e i.castSucc∈({e j.castSucc,e j.succ}:Finset V) := by rw [←h]; exact mem_insert_self _ _
      simpa only [mem_insert,mem_singleton] using hh
    have hy : e i.succ=e j.castSucc ∨ e i.succ=e j.succ := by
      have hh : e i.succ∈({e j.castSucc,e j.succ}:Finset V) := by rw [←h]; exact mem_insert_of_mem (mem_singleton_self _)
      simpa only [mem_insert,mem_singleton] using hh
    rcases hx with hh|hh
    · exact Fin.castSucc_injective _ (hC hh)
    · have h₁ := congrArg Fin.val (hC hh)
      rcases hy with hh'|hh'
      · have h₂ := congrArg Fin.val (hC hh')
        change i.val = j.val + 1 at h₁
        change i.val + 1 = j.val at h₂
        omega
      · have h₂ := congrArg Fin.val (hC hh')
        change i.val = j.val + 1 at h₁
        change i.val + 1 = j.val + 1 at h₂
        omega
  unfold nativeBoundedPathPairs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]

set_option maxHeartbeats 3000000 in
theorem native_reference_ball_expected_size (R : Finset V) (S : Finset V) (d : ℕ)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    pathMean (bitField (E:=Finset V) q hq h1)
      (fun w=>((nativePeelBall (referenceRosterGraph R w) d S).card:ℝ))≤
      (S.card:ℝ)*∑ j : Fin (d+1),((Fintype.card V:ℝ)*q)^j.val := by
  let P := bitField (E:=Finset V) q hq h1
  let valid (w : Finset V→Bool) (c : nativeBoundedPathCode S d) :=
    Function.Injective (nativeBoundedPathLabel c) ∧ allPresent (nativeBoundedPathPairs c) w
  let out (c : nativeBoundedPathCode S d) := nativeBoundedPathLabel c (Fin.last c.1.val)
  let good (w : Finset V→Bool) := univ.filter (valid w)
  have hC (w : Finset V→Bool) :
      (nativePeelBall (referenceRosterGraph R w) d S).card≤(good w).card := by
    refine (card_le_card (t:=(good w).image out) ?_).trans card_image_le
    intro v hv
    obtain ⟨j,hj,u,hu,e,h0,hLast,hAdj⟩ := native_peel_ball_label_path _ S d v hv
    let c : nativeBoundedPathCode S d := ⟨⟨j,Nat.lt_succ_of_le hj⟩,⟨⟨u,hu⟩,fun i=>e i.succ⟩⟩
    have hLabel : nativeBoundedPathLabel c=(e : Fin (j+1)→V) := by
      funext i
      refine Fin.cases ?_ (fun _=>rfl) i
      exact h0.symm
    have hAll : allPresent (nativeBoundedPathPairs c) w := by
      intro e' he'
      obtain ⟨i,_,rfl⟩ := mem_image.mp he'
      rw [hLabel]
      exact (hAdj i).2.2.2
    have hOut : out c=v := by unfold out; rw [hLabel]; exact hLast
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hLabel.symm ▸ e.injective,hAll⟩,hOut⟩
  have hA : pathMean P (fun w=>((nativePeelBall (referenceRosterGraph R w) d S).card:ℝ))≤pathMean P (fun w=>((good w).card:ℝ)) := by
    unfold pathMean
    exact sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left
      (by change ((nativePeelBall (referenceRosterGraph R w) d S).card:ℝ)≤((good w).card:ℝ); exact_mod_cast hC w) (P.nonneg w))
  refine hA.trans ?_
  rw [native_card_mean_as_sum_events]
  have hEvt (c : nativeBoundedPathCode S d) : eventProb P (fun w=>c∈good w)≤q^c.1.val := by
    by_cases hc : Function.Injective (nativeBoundedPathLabel c)
    · have he : (fun w=>c∈good w)=allPresent (nativeBoundedPathPairs c) := by
        funext w
        exact propext (by simp [good,valid,hc])
      rw [he,eventProb_all_present,native_path_pairs_card_of_injective c hc]
    · have he : (fun w=>c∈good w)=(fun _=>False) := by
        funext w
        exact propext (by simp [good,valid,hc])
      rw [he]
      simp only [eventProb,ite_false,sum_const_zero]
      positivity
  refine (sum_le_sum (fun c _=>hEvt c)).trans_eq ?_
  change ∑ c : Σ j : Fin (d+1), ↥S×(Fin j.val→V),q^c.1.val=_
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  change (∑ _y : ↥S × (Fin j.val→V),q^j.val)=_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow]
  ring

#print axioms native_reference_ball_expected_size
end
end JSP960.CriticalQuery.FixedSample

