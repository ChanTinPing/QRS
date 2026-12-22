module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWPoissonMean
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

private theorem pgw_mean_const {X : Type*} [Fintype X] (P : FiniteLaw X) (a : ℝ) :
    pathMean P (fun _=>a)=a := by
  unfold pathMean
  rw [←sum_mul,P.total,one_mul]

private theorem pgw_mean_add_const {X : Type*} [Fintype X] (P : FiniteLaw X)
    (f : X→ℝ) (a : ℝ) :
    pathMean P (fun x=>f x+a)=pathMean P f+a := by
  unfold pathMean
  simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]

def nativePGWPopCount (W : ℕ) : (n : ℕ) → Path (Option (Fin (W+3))) n → ℕ
  | 0,_ => 0
  | n+1,tr => (if tr.1.isSome then 1 else 0)+nativePGWPopCount W n tr.2

theorem native_pgw_one_mean (s W : ℕ) (μ : ℝ) (hμ : 0≤μ) (h : List (Option (Fin (W+3)))) :
    pathMean (forestPlantedVisibleKernel s W μ hμ h)
      (fun x=>(forestPlantedVisibleWidth s W (x::h):ℝ)+(1-μ)*(if x.isSome then 1 else 0))≤
    forestPlantedVisibleWidth s W h := by
  by_cases hh : forestPlantedVisibleWidth s W h=0
  · simp [forestPlantedVisibleKernel,hh,pathMean,dummy,forestPlantedVisibleWidth]
  · rw [forestPlantedVisibleKernel,ite_eq_right hh,pathMean_mapLaw]
    have hv : 1≤forestPlantedVisibleWidth s W h := by omega
    have he (x : Fin (W+3)) :
        (forestPlantedVisibleWidth s W (some x::h):ℝ)+(1-μ)*(if (some x).isSome then 1 else 0)=
        ((forestPlantedVisibleWidth s W h:ℝ)-μ)+(x.val:ℝ) := by
      simp [forestPlantedVisibleWidth,Nat.cast_sub hv]
      ring
    have hf : ((fun x : Option (Fin (W+3))=>(forestPlantedVisibleWidth s W (x::h):ℝ)+
        (1-μ)*(if x.isSome then 1 else 0)) ∘ some) =
        fun x : Fin (W+3)=>(x.val:ℝ)+((forestPlantedVisibleWidth s W h:ℝ)-μ) := by
      funext x
      exact (he x).trans (add_comm _ _)
    rw [hf,pgw_mean_add_const]
    linarith only [native_pgw_count_mean W μ hμ]

theorem native_pgw_width_pop_mean (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Option (Fin (W+3)))) (n : ℕ) :
    pathMean (pathLaw (forestPlantedVisibleKernel s W μ hμ) h n)
      (fun tr=>(forestPlantedVisibleWidth s W (finalHistory n h tr):ℝ)+
        (1-μ)*(nativePGWPopCount W n tr:ℝ))≤forestPlantedVisibleWidth s W h := by
  let K := forestPlantedVisibleKernel s W μ hμ
  induction n generalizing h with
  | zero => simp only [finalHistory,nativePGWPopCount,Nat.cast_zero,mul_zero,add_zero,pgw_mean_const,le_refl]
  | succ n ih =>
    erw [pathLaw,pathMean_join_exact]
    refine (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left ?_ ((K h).nonneg x))).trans
      (native_pgw_one_mean s W μ hμ h)
    have hEq (tr : Path (Option (Fin (W+3))) n) :
        (forestPlantedVisibleWidth s W (finalHistory (n+1) h (x,tr)):ℝ)+
          (1-μ)*(nativePGWPopCount W (n+1) (x,tr):ℝ) =
        ((forestPlantedVisibleWidth s W (finalHistory n (x::h) tr):ℝ)+
          (1-μ)*(nativePGWPopCount W n tr:ℝ)) + (1-μ)*(if x.isSome then 1 else 0) := by
      simp only [finalHistory,nativePGWPopCount,Nat.cast_add]
      cases x with
      | none => simp
      | some a => simp; ring
    simp only [hEq,pgw_mean_add_const]
    exact add_le_add_left (ih (x::h)) _

theorem native_pgw_unfinished_uses_every_pop (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Option (Fin (W+3)))) (n : ℕ) (tr : Path (Option (Fin (W+3))) n)
    (hp : 0<(pathLaw (forestPlantedVisibleKernel s W μ hμ) h n).mass tr)
    (hLeft : 0<forestPlantedVisibleWidth s W (finalHistory n h tr)) :
    nativePGWPopCount W n tr=n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rcases tr with ⟨x,tr⟩
    let K := forestPlantedVisibleKernel s W μ hμ
    have hp' : 0<(K h).mass x*(pathLaw K (x::h) n).mass tr := hp
    have hx : 0<(K h).mass x := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn ((pathLaw K (x::h) n).nonneg tr))) hp'
    have ht : 0<(pathLaw K (x::h) n).mass tr := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le hn)) hp'
    have hTail : nativePGWPopCount W n tr=n := ih (x::h) tr ht hLeft
    cases x with
    | some a => simp [nativePGWPopCount,hTail,Nat.add_comm]
    | none =>
      have habs : ∀ (m : ℕ) (g : List (Option (Fin (W+3)))) (u : Path (Option (Fin (W+3))) m),
          forestPlantedVisibleWidth s W g=0 →
          0<(pathLaw K g m).mass u →
          forestPlantedVisibleWidth s W (finalHistory m g u)=0 := by
        intro m g u hz hu
        induction m generalizing g with
        | zero => exact hz
        | succ m ih =>
          rcases u with ⟨a,u⟩
          have he : a=none := by
            by_contra hn
            change 0<(K g).mass a*(pathLaw K (a::g) m).mass u at hu
            have hh : (K g).mass a=0 := by simp [K,forestPlantedVisibleKernel,hz,dummy,hn]
            rw [hh,zero_mul] at hu
            exact (lt_irrefl _) hu
          subst a
          have hq : forestPlantedVisibleWidth s W (none::g)=0 := rfl
          have hp'' : 0<(pathLaw K (none::g) m).mass u := by
            change 0<(K g).mass none*(pathLaw K (none::g) m).mass u at hu
            simpa [K,forestPlantedVisibleKernel,hz,dummy] using hu
          exact ih (none::g) u hq hp''
      exact (Nat.not_lt_zero _ (by
        rw [show forestPlantedVisibleWidth s W (finalHistory (n+1) h (none,tr))=0 from
          habs n (none::h) tr rfl ht] at hLeft
        exact hLeft)).elim

theorem native_pgw_unfinished_tail (s W T : ℕ) (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) (hT : 0<T) :
    eventProb (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] T)
      (fun tr=>0<forestPlantedVisibleWidth s W (finalHistory T [] tr))≤
      (s:ℝ)/((1-μ)*(T:ℝ)) := by
  let P := pathLaw (forestPlantedVisibleKernel s W μ hμ) [] T
  have hDen : 0<(1-μ)*(T:ℝ) := mul_pos (sub_pos.mpr hμ1) (Nat.cast_pos.mpr hT)
  apply (le_div_iff₀ hDen).mpr
  refine le_trans ?_ (native_pgw_width_pop_mean s W μ hμ [] T)
  unfold eventProb pathMean
  rw [sum_mul]
  refine sum_le_sum fun tr _=>?_
  by_cases h : 0<forestPlantedVisibleWidth s W (finalHistory T [] tr)
  · rw [ite_eq_left h]
    by_cases hp : 0<P.mass tr
    · have hp' := native_pgw_unfinished_uses_every_pop s W μ hμ [] T tr hp h
      dsimp only
      rw [hp']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hp.le
    · have hz : P.mass tr=0 := le_antisymm (le_of_not_gt hp) (P.nonneg _)
      change P.mass tr*_≤P.mass tr*_
      rw [hz,zero_mul,zero_mul]
  · rw [ite_eq_right h,zero_mul]
    exact mul_nonneg (P.nonneg _) (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hμ1.le) (Nat.cast_nonneg _)))

#print axioms native_pgw_unfinished_tail
end
end JSP960.CriticalQuery.FixedSample
