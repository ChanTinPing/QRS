module

public import CriticalQueryActualLateNativeCyclicPGWPoissonGroup
public import CriticalQueryActualLateNativeCyclicPacketBounds
@[expose] public section

namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable Reference FixedSample
open scoped Classical
noncomputable section

def nativePoissonSaturate (s k : ℕ) : Option (Fin s) :=
  if hk : k<s then some ⟨k,hk⟩ else none

private theorem native_poisson_saturate_add {s : ℕ} (a b : ℕ) :
    addWindow (nativePoissonSaturate s a,nativePoissonSaturate s b)=nativePoissonSaturate s (a+b) := by
  by_cases ha : a<s <;> by_cases hb : b<s
  · by_cases hh : a+b<s
    · simp [nativePoissonSaturate,ha,hb,hh,addWindow]
    · simp [nativePoissonSaturate,ha,hb,hh,addWindow]
  · have hab : ¬a+b<s := by omega
    simp [nativePoissonSaturate,ha,hb,hab,addWindow]
  · have hab : ¬a+b<s := by omega
    simp [nativePoissonSaturate,ha,hb,hab,addWindow]
  · have hab : ¬a+b<s := by omega
    simp [nativePoissonSaturate,ha,hb,hab,addWindow]

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- Multiplicities of active physical coordinates, clipped only after
pooling by color. Packet overflow can be sent to any convention; here
it is counted as active and is charged by the separate error event. -/
def nativePoissonPhysicalCount (f : I→L) (W : ℕ) (x : I→Option (Fin 2)) :
    L→Option (Fin (W+2)) :=
  fun l=>nativePoissonSaturate (W+2) (∑ i : nativePoissonFibre f l,if x i.val=some 0 then 0 else 1)

private theorem native_count_fold_when_small (W m : ℕ)
    (w : Path (Option (Fin (W+2))) m) (T : Fin m→ℕ)
    (h : ∀ i,nativePoissonPathEquiv m w i=nativePoissonSaturate (W+2) (T i)) :
    countFold W m w=nativePoissonSaturate (W+2) (∑ i,T i) := by
  induction m with
  | zero => simp [countFold,nativePoissonSaturate]
  | succ m ih =>
    have h0 : w.1=nativePoissonSaturate (W+2) (T 0) := h 0
    have hs (i : Fin m) : nativePoissonPathEquiv m w.2 i=
        nativePoissonSaturate (W+2) (T i.succ) := h i.succ
    rw [countFold,h0,ih w.2 (fun i=>T i.succ) hs,native_poisson_saturate_add,Fin.sum_univ_succ]

set_option maxHeartbeats 3900000 in
theorem native_poisson_physical_count_tv (f : I→L) (W : ℕ) (a : I→ℝ) (ha : ∀i,0≤a i) :
    let P := piLaw fun i=>window (a i) (ha i) 2
    let Q := poiColors (fun l=>∑ i : nativePoissonFibre f l,a i.val)
      (fun l=>sum_nonneg (s:=(univ : Finset (nativePoissonFibre f l))) (fun i _=>ha i.val)) W
    EventTVBound (mapLaw P (nativePoissonPhysicalCount f W)).mass Q.mass (∑ i,(a i)^2) := by
  intro P Q
  let R := piLaw fun i=>window (a i) (ha i) (W+2)
  let lo := fun x : I→Option (Fin (W+2))=>fun i=>nativePoissonShrink 2 (W+2) (x i)
  let g := fun x : I→Option (Fin (W+2))=>outputColors (nativePoissonFibreCard f) W (nativePoissonGroupedTapes f x)
  let h := fun x : I→Option (Fin (W+2))=>nativePoissonPhysicalCount f W (lo x)
  have hlo : mapLaw R lo=P := native_poisson_shrink_independent (by omega) a ha
  have hg : mapLaw R g=Q := native_poisson_partition_aggregation f W a ha
  have hh : mapLaw R h=mapLaw P (nativePoissonPhysicalCount f W) := by
    have h := mapLaw_composite R lo (nativePoissonPhysicalCount f W)
    rw [hlo] at h
    exact h.symm
  let bad := fun x : I→Option (Fin (W+2))=>∃ i,lo x i=none
  have hb : eventProb R bad≤∑ i,(a i)^2 := by
    have he : eventProb R bad=eventProb P (fun x=>∃ i,x i=none) := by
      rw [←hlo,native_eventProb_mapLaw_pullback]
      rfl
    rw [he]
    exact forest_packet_overflow_tail a ha
  have he (x : I→Option (Fin (W+2))) (hx : ¬bad x) : g x=h x := by
    funext l
    let N := nativePoissonFibreCard f l
    let T := fun i : Fin N=>if lo x (nativePoissonFibreIndex f l i).val=some 0 then 0 else 1
    have hLetter (i : Fin N) :
        nativePoissonPathEquiv N (nativePoissonGroupedTapes f x l) i=
          nativePoissonSaturate (W+2) (T i) := by
      rw [native_poisson_grouped_tapes_letter]
      let a₀ := (nativePoissonFibreIndex f l i).val
      have hn : lo x a₀≠none := fun he=>hx ⟨a₀,he⟩
      change x a₀=nativePoissonSaturate (W+2) (if lo x a₀=some 0 then 0 else 1)
      cases hA : x a₀ with
      | none => exact (hn (by simp [lo,hA,nativePoissonShrink])).elim
      | some j =>
        by_cases hj : j.val<2
        · have hb : j.val=0∨j.val=1 := by omega
          have hLo : lo x a₀=some (⟨j.val,hj⟩ : Fin 2) := by simp [lo,hA,nativePoissonShrink]; omega
          rw [hLo]
          rcases hb with hj₀|hj₁
          · have hE : (⟨j.val,hj⟩ : Fin 2)=0 := Fin.ext hj₀
            simp [hE,nativePoissonSaturate]
            exact Fin.ext hj₀
          · have hE : (⟨j.val,hj⟩ : Fin 2)=1 := Fin.ext hj₁
            simp [hE,nativePoissonSaturate]
            exact Fin.ext hj₁
        · exact (hn (by simp [lo,hA,nativePoissonShrink]; omega)).elim
    change countFold W N (nativePoissonGroupedTapes f x l)=_
    rw [native_count_fold_when_small W N _ T hLetter]
    congr 1
    exact Fintype.sum_equiv (nativePoissonFibreIndex f l) _ _ (fun _=>rfl)
  rw [←hh,←hg]
  intro D
  have hSum (P : FiniteLaw (L→Option (Fin (W+2)))) :
      (∑ z∈D,P.mass z)=eventProb P (fun z=>z∈D) := by
    unfold eventProb
    calc
      _ = ∑ z∈univ.filter (fun z=>z∈D),P.mass z := by
        rw [filter_mem_eq_inter,univ_inter]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro z _
        by_cases hZ : z∈D <;> simp [hZ]
  rw [hSum,hSum]
  change |eventProb (mapLaw R h) (fun z=>z∈D)-eventProb (mapLaw R g) (fun z=>z∈D)|≤_
  rw [native_eventProb_mapLaw_pullback,native_eventProb_mapLaw_pullback]
  refine le_trans ?_ hb
  unfold eventProb
  simp only [Function.comp_apply]
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  by_cases hBad : bad x
  · rw [ite_eq_left hBad]
    by_cases hA : h x∈D <;> by_cases hB : g x∈D <;>
      simp [hA,hB,abs_of_nonneg (R.nonneg x),R.nonneg x]
  · rw [ite_eq_right hBad]
    by_cases hA : h x∈D
    · have hB : g x∈D := (he x hBad).symm ▸ hA
      rw [ite_eq_left hA,ite_eq_left hB,sub_self,abs_zero]
    · have hB : g x∉D := (he x hBad).symm ▸ hA
      rw [ite_eq_right hA,ite_eq_right hB,sub_self,abs_zero]

#print axioms native_poisson_physical_count_tv
end
end JSP960.CriticalQuery.Poissonization
