module

public import BookPrivateCavitySameMReservoirCutSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E V K : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

def cutSelector (S : Finset V) (v : V) : Bool := decide (v∉S)

def cutSelectorEquiv : Finset V ≃ (V→Bool) where
  toFun := cutSelector
  invFun := fun s => Finset.univ.filter (fun v => s v=false)
  left_inv := by intro S; ext v; simp [cutSelector]
  right_inv := by
    intro s
    funext v
    cases h : s v <;> simp [h,cutSelector]

omit [Fintype V] in
theorem signActivity_cut_eq (L : Finset E) (u v : E→V) (S : Finset V) (e : E) (he : e∈L)
    (huv : u e≠v e) (z : ℝ) :
    signActivity (fun e => {u e,v e}) (cutSelector S) (fun _ => z) e =
      if e∈crossingSet L u v S then -z else z := by
  rw [signActivity_edge_cut (fun e : E => ({u e,v e} : Finset V)) (cutSelector S) (fun _ : E => z) e (u e) (v e) rfl huv]
  simp only [crossingSet,Finset.mem_filter,he,true_and]
  by_cases hu : u e∈S <;> by_cases hv : v e∈S <;> simp [cutSelector,hu,hv]

omit [Fintype V] in
theorem exact_signed_matches_walsh (L : Finset E) (A : Finset K) (C : K→Finset E)
    (u v : E→V) (hUV : ∀ e∈L,u e≠v e) (S : Finset V) (a : ℝ) (t : ℕ) :
    exactSizeSigned L A C (crossingSet L u v S) a t =
      (parityWalsh (L.powerset.filter (fun I => Compatible A C I ∧ I.card=t))
       (incidenceBoundary (fun e => {u e,v e})) (fun I => ∏ _∈I,a) (cutSelector S) : ℝ) := by
  rw [incidenceParityWalsh_eq_signedTerms]
  unfold exactSizeSigned
  rw [Complex.ofReal_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases h : Compatible A C I ∧ I.card=t
  · rw [if_pos h]
    push_cast
    simp only [h,if_true]
    refine Finset.prod_congr rfl fun e he => ?_
    have hL := (Finset.mem_powerset.mp hI) he
    rw [signActivity_cut_eq L u v S e hL (hUV e hL) a]
    by_cases hv : e∈crossingSet L u v S <;> simp [signedActivitySet,hv]
  · simp [h]

theorem exact_parity_cut_inversion (L : Finset E) (A : Finset K) (C : K→Finset E)
    (u v : E→V) (hUV : ∀ e∈L,u e≠v e) (p : Finset V) (a : ℝ) (t : ℕ) :
    ((Fintype.card (V→Bool):ℂ) *
       (paritySizePartition L A C t (incidenceBoundary (fun e => {u e,v e})) p (fun _ => a) : ℝ)) =
      ∑ S : Finset V, (colorChar p (cutSelector S):ℂ)*exactSizeSigned L A C (crossingSet L u v S) a t := by
  have h := paritySizePartition_fourier L A C t (incidenceBoundary (fun e => {u e,v e})) p (fun _ => a)
  have hN : 0<(Fintype.card (V→Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have h' := (eq_div_iff hN.ne').mp h
  have h'' := congrArg (fun x : ℝ => (x:ℂ)) h'
  push_cast at h''
  rw [mul_comm]
  refine h''.trans ?_
  exact Fintype.sum_equiv (cutSelectorEquiv (V:=V)).symm _ _
    (fun s => by rw [exact_signed_matches_walsh L A C u v hUV]; simp [←show ∀ S, cutSelectorEquiv S=cutSelector S from fun _ => rfl])

end JSP960.BookPrivateCavity.SameM.Reservoir
