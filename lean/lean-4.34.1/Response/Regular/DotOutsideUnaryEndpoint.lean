module

public import Response.Regular.DotOutsideCavityList
public import Response.Regular.DotOutsideSchedule
public import Response.ER.Words
public import Mathlib.Data.Finset.Insert
@[expose] public section

/-! The all-unary endpoint: complete the selected physical sockets by erasing
the missing marks, then evaluate the full occupancy product exactly. -/

open Finset Equiv Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

variable {N k : ℕ} {V : Type} [DecidableEq V] [Fintype V]

def slotWord (σ : SocketPerm N) (base : ℕ) : ℕ → List (Fin N)
  | 0 => []
  | h+1 => if fit : base+h < N then σ ⟨base+h,fit⟩ :: slotWord σ base h else slotWord σ base h

omit [DecidableEq V] [Fintype V] in
theorem unaryPrefix_word (σ : SocketPerm N) (base : ℕ) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) (h : ℕ) :
    unaryPrefix σ base hk a E h = unaryList hk a E (slotWord σ base h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [unaryPrefix,unaryAt,slotWord,ih]
    split <;> rfl

omit [DecidableEq V] [Fintype V] in
theorem slotWord_mem (σ : SocketPerm N) {base h : ℕ} (fit : base+h ≤ N) (x : Fin N) :
    x ∈ slotWord σ base h ↔ base ≤ (σ.symm x).val ∧ (σ.symm x).val < base+h := by
  induction h with
  | zero => simp [slotWord]
  | succ h ih =>
    have hf : base+h < N := by omega
    have atEnd : x = σ ⟨base+h,hf⟩ ↔ (σ.symm x).val = base+h := by
      constructor
      · intro he; rw [he,σ.symm_apply_apply]
      · intro he
        apply σ.symm.injective
        rw [σ.symm_apply_apply]
        exact Fin.ext he
    simp only [slotWord, dite_eq_left hf,List.mem_cons,atEnd,ih (by omega)]
    omega

omit [DecidableEq V] [Fintype V] in
theorem slotWord_nodup (σ : SocketPerm N) {base h : ℕ} (fit : base+h ≤ N) :
    (slotWord σ base h).Nodup := by
  induction h with
  | zero => simp [slotWord]
  | succ h ih =>
    have hf : base+h < N := by omega
    simp only [slotWord,dite_eq_left hf,List.nodup_cons]
    refine ⟨?_,ih (by omega)⟩
    intro mem
    have H := (slotWord_mem σ (show base+h≤N by omega) _).mp mem
    rw [σ.symm_apply_apply] at H
    exact (Nat.lt_irrefl _) H.2

omit [DecidableEq V] [Fintype V] in
theorem slotWord_full (σ : SocketPerm N) :
    (slotWord σ 0 N).Perm (univ : Finset (Fin N)).toList := by
  apply (List.perm_ext_iff_of_nodup (slotWord_nodup σ (by omega)) (nodup_toList _)).mpr
  intro x
  simp only [mem_toList,mem_univ]
  exact iff_true_intro ((slotWord_mem (base:=0) (h:=N) σ (by omega) x).mpr ⟨Nat.zero_le _,by simp⟩)

omit [DecidableEq V] [Fintype V] in
theorem unaryList_lift (hk : 2 ≤ k) (a : UnitInterval) {W : Type}
    (p : W → V) (onto : Function.Surjective p) (E : Ensemble V k) (L : List W) :
    unaryList hk a (liftEnsemble p onto E) L =
      liftEnsemble p onto (unaryList hk a E (L.map p)) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [unaryList,ih,lift_advance_unary]

theorem full_unary_occupancy (hk : 2 ≤ k) (a : UnitInterval)
    (p : Fin N → V) (onto : Function.Surjective p) (d m : ℕ)
    (counts : ∀ v : V, ((univ : Finset (Fin N)).toList.map p).count v = d)
    (σ : SocketPerm N) :
    survival m (unaryPrefix σ 0 hk a (liftEnsemble p onto (initial univ)) N) =
      (Response.Regular.Z ((1-a.val)/k) k d)^((Fintype.card V:ℝ)*(alpha m)) := by
  rw [unaryPrefix_word,unaryList_lift,lift_preserves_survival]
  let L := (slotWord σ 0 N).map p
  have LC (v : V) : L.count v = d :=
    ((slotWord_full σ).map p).count_eq v |>.trans (counts v)
  have M := cavity_product_list hk a _ 1 (free_start (V:=V) (k:=k)) L
    (fun i _ => mem_univ i)
  unfold survival
  rw [free_end _ M]
  simp_rw [LC]
  have hargs : ∀ x ∈ List.replicate d a.val, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    have eq : x=a.val := (List.eq_of_mem_replicate hx)
    rw [eq]
    exact a.property
  have hz : 0 ≤ Response.Regular.Z ((1-a.val)/k) k d := by
    rw [← regular_vertex_identity hk]
    have H := bounds hk _ hargs
    exact H.1.trans H.2.1
  rw [one_mul,prod_const,card_univ,← rpow_natCast_mul hz]

omit [DecidableEq V] [Fintype V] in
theorem unary_erasure_completion (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) (m T r : ℕ) (fit : T+r ≤ N) :
    (a.val^(alpha m))^r * survival m (unaryPrefix σ 0 hk a E T) ≤
      survival m (unaryPrefix σ 0 hk a E (T+r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : 0 ≤ a.val^(alpha m) := rpow_nonneg a.property.1 _
    have hf : 0+(T+r) < N := by omega
    change _ ≤ survival m (unaryPrefix σ 0 hk a E ((T+r)+1))
    simp only [unaryPrefix,unaryAt,dite_eq_left hf]
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hp).trans
       (unary_erase_lower hk m _ _ a)


theorem mixPay_unary_endpoint (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (p : Fin N → V) (onto : Function.Surjective p) (d m T : ℕ) (hT : T ≤ N)
    (counts : ∀ v : V, ((univ : Finset (Fin N)).toList.map p).count v = d) :
    mixPay hk a (liftEnsemble p onto (initial univ)) m T 0 ≤
      (Response.Regular.Z ((1-a.val)/k) k d)^((Fintype.card V:ℝ)*(alpha m)) /
        (a.val^(alpha m))^(N-T) := by
  let E := liftEnsemble p onto (initial (univ : Solutions V k))
  let b := a.val^(alpha m)
  let z := (Response.Regular.Z ((1-a.val)/k) k d)^((Fintype.card V:ℝ)*(alpha m))
  change mixPay hk a E m T 0 ≤ z/b^(N-T)
  have bpos : 0 < b := rpow_pos_of_pos ha _
  have H (σ : SocketPerm N) : killedPayoff σ hk a m E 0 T ≤ z/b^(N-T) := by
    have cut := unary_erasure_completion σ hk a E m T (N-T) (by omega)
    rw [Nat.add_sub_of_le hT,full_unary_occupancy hk a p onto d m counts σ] at cut
    simp only [killedPayoff,Nat.mul_zero,zero_add,ite_eq_left hT,stateOf,edgePrefix]
    exact (le_div_iff₀ (pow_pos bpos _)).mpr (by simpa [b,z,mul_comm] using cut)
  have cpos : 0 < (Fintype.card (SocketPerm N):ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 : mixPay hk a E m T 0 = probabilityPay hk a E m 0 T := by
    simp [mixPay,pricedBinomial]
  rw [h0]
  unfold probabilityPay totalPay
  apply (div_le_iff₀ cpos).mpr
  calc
    _ ≤ ∑ _σ : SocketPerm N, z/b^(N-T) := sum_le_sum fun σ _ => H σ
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

#print axioms mixPay_unary_endpoint

#print axioms full_unary_occupancy
#print axioms unary_erasure_completion
end Response.Regular.DotOuter
