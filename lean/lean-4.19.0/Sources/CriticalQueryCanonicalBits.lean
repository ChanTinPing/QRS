module

public import CriticalQueryActualJointView
public import CriticalQueryCanonicalEarlyLaw
@[expose] public section

/-!
# The local retained-label kernel emits exactly the ordered bit readout
No relabeling, extra randomization or independence is inserted when the
real canonical kernel is passed to the marked Hellinger theorem.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V A B : Type*} [Fintype V] [DecidableEq V]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] in
theorem mass_as_indicator (P : FiniteLaw A) (a : A) :
    P.mass a=pathMean P (fun b=>if b=a then 1 else 0) := by
  unfold pathMean
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have hf : (univ : Finset A).filter (fun b=>b=a)={a} := by ext b; simp
  rw [hf,sum_singleton]

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem push_trans_exact (p : FiniteLaw A) (f : A→B)
    {C : Type*} [Fintype C] [DecidableEq C] (g : B→C) :
    mapLaw (mapLaw p f) g=mapLaw p (g∘f) := by
  apply eqLaw_of_mass
  funext c
  rw [mass_as_indicator,mass_as_indicator]
  simp only [pathMean_mapLaw,Function.comp_def]

omit [Fintype V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem readBits_inter_host (xs : List V) (U S : Finset V) (h : ∀ x∈xs,x∈U) :
    readBits xs (S∩U)=readBits xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (S.erase x) (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have he : (S∩U).erase x=S.erase x∩U := by
      ext z
      simp only [mem_inter,mem_erase]
      tauto
    change (decide (x∈S∩U),readBits xs ((S∩U).erase x)) =
      (decide (x∈S),readBits xs (S.erase x))
    rw [he,ht]
    simp only [mem_inter,hx,and_true]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem retainedSliceBitsLaw (U : Finset V) (k : ℕ) (hk : k≤U.card) (xs : List V) :
    mapLaw (retainedSliceLaw U k hk) (readBits xs)=bitsLaw U k xs hk := by
  apply eqLaw_of_mass
  funext b
  rw [mass_as_indicator,pathMean_mapLaw,pathMean_sliceLaw]
  simp only [bitsLaw,bitsMass,Function.comp_def]
  apply congrArg (sliceMean U k)
  funext S
  by_cases h : readBits xs S=b <;> simp only [h,ite_true,ite_false]

omit [Fintype B] [DecidableEq B] in
theorem canonical_pop_exact_bit_readout (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (xs : List V)
    (h : ∀ z∈xs,z∈hostHits G x U) (f : Path Bool xs.length→A) :
    mapLaw (arrivalLaw G (.pop x U k hk)) (fun z=>f (readBits xs (retainedPayload z))) =
      mapLaw (bitsLaw U k xs hk) f := by
  rw [arrivalLaw,push_trans_exact,trueReadSubset,push_trans_exact,←retainedSliceBitsLaw,push_trans_exact]
  apply congrArg (mapLaw (retainedSliceLaw U k hk))
  funext S
  simp only [Function.comp_def,retainedPayload,readBits_inter_host xs _ S h]

omit [Fintype B] [DecidableEq B] in
theorem canonical_root_readout_constant (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hU : U.Nonempty) (out : Arrival (V:=V)→A) (a : A)
    (h : ∀ x,out (some (.inr x))=a) :
    ∀ y,(mapLaw (arrivalLaw G (.root U hU)) out).mass y=if y=a then 1 else 0 := by
  intro y
  rw [arrivalLaw,push_trans_exact,mass_as_indicator,pathMean_mapLaw]
  simp only [Function.comp_def,h,pathMean]
  by_cases he : y=a
  · rw [ite_eq_left he]
    simp [he,(uniformRootLaw U hU).total]
  · have hne : a≠y := Ne.symm he
    simp [he,hne]

#print axioms canonical_pop_exact_bit_readout
end
end JSP960.CriticalQuery.FixedSample
