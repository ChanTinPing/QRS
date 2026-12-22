module

public import CriticalQueryActualLateCountNoise
public import CriticalQueryActualStencilWholeProduct
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem actual_late_takeTape_positive {Z : Type*} [Fintype Z]
    (L : List Z→FiniteLaw Z) (n m : ℕ) (hm : m≤n) (h : List Z) (w : Path Z n)
    (hw : 0<(pathLaw L h n).mass w) :
    0<(pathLaw L h m).mass (takeTape n m hm w) := by
  induction n generalizing m h with
  | zero =>
    have he : m=0 := by omega
    subst m
    simp [takeTape,pathLaw,nilLaw]
  | succ n ih =>
    cases m with
    | zero => simp [takeTape,pathLaw,nilLaw]
    | succ m =>
      change 0<(L h).mass w.1*(pathLaw L (w.1::h) n).mass w.2 at hw
      exact mul_pos (pos_of_mul_pos_left hw ((pathLaw L (w.1::h) n).nonneg _))
        (ih m (Nat.le_of_succ_le_succ hm) (w.1::h) w.2 (pos_of_mul_pos_right hw ((L h).nonneg _)))

theorem actual_late_prefix_history_suffix {Z : Type*}
    (n m : ℕ) (hm : m≤n) (h : List Z) (w : Path Z n) :
    finalHistory m h (takeTape n m hm w)<:+finalHistory n h w := by
  induction n generalizing m h with
  | zero =>
    have he : m=0 := by omega
    subst m
    exact List.suffix_refl _
  | succ n ih =>
    cases m with
    | zero =>
      exact (List.suffix_cons w.1 h).trans (ih 0 (Nat.zero_le n) (w.1::h) w.2)
    | succ m => exact ih m (Nat.le_of_succ_le_succ hm) (w.1::h) w.2

theorem actual_late_suffix_as_prefix {Z : Type*} (n : ℕ) (w : Path Z n)
    (s : List Z) (hs : s<:+finalHistory n [] w) :
    ∃ m : Fin (n+1),s=finalHistory m.val [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w) := by
  have hh : (finalHistory n [] w).length=n := by simp [length_finalHistory_ordinal]
  have hsL : s.length≤n := by simpa only [hh] using List.IsSuffix.length_le hs
  let m : Fin (n+1) := ⟨s.length,Nat.lt_succ_of_le hsL⟩
  refine ⟨m,?_⟩
  have hS := actual_late_prefix_history_suffix n m.val (Nat.le_of_lt_succ m.isLt) [] w
  have hT : (finalHistory m.val [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w)).length=s.length := by
    simp [length_finalHistory_ordinal,m]
  rw [List.suffix_iff_eq_drop] at hs hS
  rw [hT] at hS
  exact hs.trans hS.symm

theorem literal_reference_count_width_roots_tail {W : ℕ} (C r K M : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (hK : 0<K) (hW : C≤W+2) (hBudget : K*(C+1)≤r)
    (δ t ℓ : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) (hℓ : 0≤ℓ) (hℓK : ℓ≤(K:ℝ)) :
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
    let Z := intervalThreshold ((C:ℝ)+1) 1 (K:ℝ) ℓ
    let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
    eventMass (pathLaw L [] K) (fun w=>∃ m : Fin (K+1),
      let h := finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w)
      1+2*Z+(M:ℝ)*δ+(K:ℝ)*E < ((ordinalFromCounts h).queue.length:ℝ) ∨
        1+Z+(K:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+E)<(ordinalCountRestarts h:ℝ))≤
      (2*((K:ℝ)+1))*Real.exp (-ℓ) := by
  classical
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
  let Z := intervalThreshold ((C:ℝ)+1) 1 (K:ℝ) ℓ
  let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
  let B (w : Path (IntegerAction W) K) :=
    ∃ m : Fin (K+1),Z≤|literalReferenceNoise W C r p hp hp1
      (finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w))|
  let F (w : Path (IntegerAction W) K) :=
    ∃ m : Fin (K+1),
      let h := finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w)
      1+2*Z+(M:ℝ)*δ+(K:ℝ)*E < ((ordinalFromCounts h).queue.length:ℝ) ∨
        1+Z+(K:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+E)<(ordinalCountRestarts h:ℝ)
  change eventMass (pathLaw L [] K) F≤_
  have H := literal_reference_noise_prefix_tail W C r K p hp hp1 hK ℓ hℓ hℓK
  change eventMass (pathLaw L [] K) B≤_ at H
  apply le_trans _ H
  have hnz (w : Path (IntegerAction W) K) (hw : 0<(pathLaw L [] K).mass w) (hF : F w) : B w := by
    by_contra hB
    obtain ⟨m,hm⟩:=hF
    let v := takeTape K m.val (Nat.le_of_lt_succ m.isLt) w
    let h := finalHistory m.val [] v
    have hLive := actual_late_takeTape_positive L K m.val (Nat.le_of_lt_succ m.isLt) [] w hw
    have hScript := literal_reference_good_full_script r C p hp hp1 m.val [] v hLive
    have hGood := ordinal_count_list_good_of_script C m.val [] v True.intro hScript
    have hLen : h.length≤K := by simpa only [h,length_finalHistory_ordinal,List.length_nil,zero_add] using
      (Nat.le_of_lt_succ m.isLt)
    have hNoise (s : List (IntegerAction W)) (hs : s<:+h) :
        |literalReferenceNoise W C r p hp hp1 s|≤Z := by
      have hSF := actual_late_prefix_history_suffix K m.val (Nat.le_of_lt_succ m.isLt) [] w
      obtain ⟨i,hi⟩:=actual_late_suffix_as_prefix K w s (hs.trans hSF)
      rw [hi]
      exact le_of_lt (lt_of_not_ge (fun hh=>hB ⟨i,hh⟩))
    have hb' := literal_reference_reflected_late_width_roots C r K M p hp hp1 hW hBudget δ t Z
      hδ ht hCrit hM h hGood hLen hNoise
    exact hm.elim (fun hx=>not_lt_of_ge hb'.1 hx) (fun hx=>not_lt_of_ge hb'.2 hx)
  unfold eventMass
  simp only [sum_filter]
  apply sum_le_sum
  intro w _
  by_cases hw : 0<(pathLaw L [] K).mass w
  · by_cases hf : F w
    · rw [ite_eq_left hf,ite_eq_left (hnz w hw hf)]
    · rw [ite_eq_right hf]
      split
      · exact (pathLaw L [] K).nonneg w
      · exact le_rfl
  · have hz : (pathLaw L [] K).mass w=0 := le_antisymm (le_of_not_gt hw) ((pathLaw L [] K).nonneg _)
    simp [hz]

#print axioms literal_reference_count_width_roots_tail
end
end JSP960.CriticalQuery.FixedSample
