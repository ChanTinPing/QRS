module

public import Response.Regular.DotOutsidePhysical
@[expose] public section

/-! Count the live physical sockets and normalize the permutation sums. -/

open Finset Equiv Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

theorem laterSlots_card (N used : ℕ) : (laterSlots N used).card = N-used := by
  classical
  by_cases cap : used ≤ N
  · let e : Fin (N-used) ↪ Fin N :=
      ⟨fun i => ⟨used+i.val,by have h := i.isLt; omega⟩,by
        intro i j h
        have h' := congrArg Fin.val h
        apply Fin.ext
        change used+i.val = used+j.val at h'
        omega⟩
    have img : (univ : Finset (Fin (N-used))).map e = laterSlots N used := by
      ext i
      rw [mem_map, laterSlots,mem_filter]
      simp only [mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        change used ≤ used+j.val
        omega
      · intro hi
        have bound := i.isLt
        refine ⟨⟨i.val-used,by omega⟩,?_⟩
        apply Fin.ext
        change used+(i.val-used)=i.val
        omega
    rw [← img,card_map,card_univ,Fintype.card_fin]
  · have empty : laterSlots N used = ∅ := by
      ext i
      have il := i.isLt
      simp [laterSlots,show ¬ used ≤ (i:ℕ) by omega]
    simp [empty,show N-used=0 by omega]

variable {N k : ℕ}

def probabilityPay (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m e h : ℕ) : ℝ :=
  totalPay hk a E m e h / (Fintype.card (SocketPerm N):ℝ)

theorem probabilityPay_unit (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m e h : ℕ) : probabilityPay hk a E m e h ∈ Set.Icc (0:ℝ) 1 := by
  have hcard : 0 < (Fintype.card (SocketPerm N):ℝ) := by exact_mod_cast Fintype.card_pos
  have hb (σ : SocketPerm N) : killedPayoff σ hk a m E e h ∈ Set.Icc (0:ℝ) 1 := by
    unfold killedPayoff
    split
    · exact survival_mem _ _
    · exact ⟨le_rfl,zero_le_one⟩
  constructor
  · exact div_nonneg (sum_nonneg fun σ _ => (hb σ).1) hcard.le
  · apply (div_le_iff₀ hcard).mpr
    unfold totalPay
    rw [one_mul]
    calc
      _ ≤ ∑ _σ : SocketPerm N, (1:ℝ) := sum_le_sum fun σ _ => (hb σ).2
      _ = _ := by simp

theorem normalized_hybrid_step (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (E : Ensemble (Fin N) k) {m e h : ℕ} (fit : 2*e+h+2 ≤ N) :
    (probabilityPay hk a E m (e+1) h +
      (Response.ER.q k a.val a.val)^(alpha m)*probabilityPay hk a E m e h)/2 ≤
      (1 + 1/(2*a.val^(alpha m)*(((N-(2*e+h):ℕ):ℝ)-1))) *
        probabilityPay hk a E m e (h+1) := by
  have nnp : 0 ≤ (Fintype.card (SocketPerm N):ℝ) := Nat.cast_nonneg _
  have h := physical_hybrid_step hk a ha E (m:=m) fit
  rw [laterSlots_card] at h
  unfold probabilityPay
  simp only [← mul_div_assoc,← add_div,div_right_comm _ _ (2:ℝ)]
  exact div_le_div_of_nonneg_right h nnp

#print axioms normalized_hybrid_step
end Response.Regular.DotOuter
