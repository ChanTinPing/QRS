module

public import TrueFourCycleEffectiveOccupiedClosedRepeatWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1400000 in
theorem effective_occupied_repeated_word_with_long_arc
    (ord : X→Bool) (W : X→Matrix I I ℝ) (K r : ℕ)
    (A L B : List X) (C : X)
    {p q d : ℝ} (hp : 1≤p) (hq : 0≤q) (hd : 0≤d)
    (hL : L≠[])
    (hLen : 2*((r+1)*K)≤L.length+(B++[C]++A).length)
    (hBadL : (L.filter (fun x=>!ord x)).length≤r)
    (hBadO : ((B++[C]++A).filter (fun x=>!ord x)).length≤r)
    (hRow : ∀ x∈(L++B++[C]++A),∀ i,rowAbs (W x) i≤p)
    (hCol : ∀ x∈(L++B++[C]++A),∀ j,columnAbs (W x) j≤p)
    (hE : ∀ x∈(L++B++[C]++A),∀ i j,|W x i j|≤q)
    (hFlat : ∀ B : List X,B.length=K → (∀ x∈B,ord x=true) →
      ∀ i j,|((B.map W).prod) i j|≤d) :
    |∑ i,∑ j,∑ x,W C j i*effectiveOrderedWalkEntry (A.map W) i x*
      effectiveOrderedWalkEntry (L.map W) x x*effectiveOrderedWalkEntry (B.map W) x j| ≤
      (Fintype.card I:ℝ)*d*q*p^(L.length+(B++[C]++A).length) := by
  let O := B++[C]++A
  have hp0 : 0≤p := zero_le_one.trans hp
  have hO : O≠[] := by
    intro h
    have hl := congrArg List.length h
    simp [O] at hl
  have hLL : (L.map W)≠[] := by simpa using hL
  have hOO : (O.map W)≠[] := by simpa using hO
  have short_bound (X : List X) (hX : X.map W≠[]) (hX' : ∀ a∈X,a∈L++B++[C]++A) (i j : I) :
      |(X.map W).prod i j|≤q*p^X.length := by
    have h := effective_list_nonempty_entry_bound (X.map W) hp0 hq hX
      (fun M hM=>by obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hM; exact hRow a (hX' a ha))
      (fun M hM=>by obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hM; exact hCol a (hX' a ha))
      (fun M hM=>by obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hM; exact hE a (hX' a ha)) i j
    rw [List.length_map] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.sub_le _ _)) hq)
  have long_bound (X : List X) (hX : ∀ a∈X,a∈L++B++[C]++A)
      (hB : (X.filter (fun x=>!ord x)).length≤r) (hLo : (r+1)*K≤X.length) (i j : I) :
      |(X.map W).prod i j|≤d*p^X.length := by
    have h := effective_list_with_ordinary_block_flat ord W K r X hd hp0 hB hLo
      (fun x hx=>hRow x (hX x hx)) (fun x hx=>hCol x (hX x hx)) hFlat i j
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.sub_le _ _)) hd)
  have hOutside : (O.map W).prod=(B.map W).prod*W C*(A.map W).prod := by
    simp [O,List.map_append,List.prod_append,Matrix.mul_assoc]
  have hLR : (r+1)*K≤L.length ∨ (r+1)*K≤O.length := by unfold O; omega
  rw [effective_closed_repeating_word_exact,←hOutside]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  calc
    _ ≤ ∑ i : I,d*q*p^(L.length+O.length) := by
      refine Finset.sum_le_sum fun i _=>?_
      rcases hLR with hl|ho
      · refine (mul_le_mul (long_bound L (fun a ha=>by simp [ha]) hBadL hl i i)
            (short_bound O hOO (fun a ha=>by simpa [O,List.append_assoc] using List.mem_append_right L ha) i i)
            (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [pow_add]
        ring
      · refine (mul_le_mul (short_bound L hLL (fun a ha=>by simp [ha]) i i)
            (long_bound O (fun a ha=>by simpa [O,List.append_assoc] using List.mem_append_right L ha) hBadO ho i i)
            (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [pow_add]
        ring
    _ = _ := by simp [O,mul_assoc]

#print axioms effective_occupied_repeated_word_with_long_arc
end
end JSP960.TrueFourCycle

