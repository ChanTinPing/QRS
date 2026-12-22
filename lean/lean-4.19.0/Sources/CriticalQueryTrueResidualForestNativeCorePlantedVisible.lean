module

public import CriticalQueryTrueResidualForestNativeCorePlantedForward
public import CriticalQueryVisibleCompatibleTV
public import CriticalQueryTrueVisibleDecode
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedVisibleWidth (s W : ℕ) : List (Option (Fin (W+3)))→ℕ
  | [] => s
  | none::_ => 0
  | some x::h => forestPlantedVisibleWidth s W h-1+x.val

def forestPlantedVisibleKernel (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Option (Fin (W+3)))) : FiniteLaw (Option (Fin (W+3))) :=
  if forestPlantedVisibleWidth s W h=0 then dummy none
  else mapLaw (forestPlantedCountReference W μ hμ) some

omit [Fintype V] in
theorem forest_planted_actual_width_pop (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (x : V) (old : List V) (hPop : T.state.queue.current=x::old)
    (H : Finset V)
    (hH : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
      T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card) :
    (active (canonicalAdvance G T (some (.inl H))).state.queue).length =
      (active T.state.queue).length-1+H.card := by
  simp only [canonicalAdvance,hPop,dite_eq_left hH]
  change (active (afterPop T.state.queue H.toList)).length=_
  rw [fifo_exact_pop _ _ (by simp [hPop]),List.length_append,List.length_tail,length_toList]

omit [Fintype V] in
theorem forest_planted_fifo_width_seen (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (W : ℕ) (a : List (Arrival (V:=V)))
    (hvalid : ∀ X Y : List (Arrival (V:=V)), a=X++Y → ∀ z zs, Y=z::zs →
      let T := canonicalHistory G T₀ zs
      (T.state.queue.current=[] ∧ T.state.queue.next=[] ∧ z=none) ∨
      ∃ x old H,T.state.queue.current=x::old ∧ z=some (.inl H) ∧ H.card≤W+2 ∧
        H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card) :
    forestPlantedVisibleWidth (active T₀.state.queue).length W (a.map (forestPlantedArrivalCount (V:=V) W)) =
      (active (canonicalHistory G T₀ a).state.queue).length := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    have hvalid' : ∀ X Y : List (Arrival (V:=V)), a=X++Y → ∀ z zs, Y=z::zs →
      let T := canonicalHistory G T₀ zs
      (T.state.queue.current=[] ∧ T.state.queue.next=[] ∧ z=none) ∨
      ∃ x old H,T.state.queue.current=x::old ∧ z=some (.inl H) ∧ H.card≤W+2 ∧
        H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := by
      intro X Y hY x xs hY'
      exact hvalid (z::X) Y (by rw [hY]; rfl) x xs hY'
    obtain ⟨hA,hB,hz⟩|⟨x,old,H,hPop,hz,hHW,hH⟩ := hvalid [] (z::a) rfl z a rfl
    · subst z
      simp [canonicalHistory,forestPlantedArrivalCount,forestPlantedVisibleWidth,canonicalAdvance,hA,hB,active]
    · subst z
      simp only [List.map_cons,forestPlantedArrivalCount,forestPlantedVisibleWidth,canonicalHistory,ih hvalid']
      rw [forest_planted_actual_width_pop G _ x old hPop H hH]
      have he : (offspringCountWindow W H).val=H.card := Nat.min_eq_right hHW
      rw [he]

theorem forest_planted_count_tape_tv (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (W : ℕ) (μ h : ℝ) (hμ : 0≤μ) (hh : 0<h) (hμh : h≤μ)
    (cost : List (Arrival (V:=V))→ℝ) (n : ℕ) (e : ℝ) (he : 0≤e)
    (hBudget : ∀ a : List (Arrival (V:=V)), 2≤cost a ∨
      let T := canonicalHistory G T₀ a
      let s := (active T₀.state.queue).length
      let w := forestPlantedVisibleWidth s W (a.map (forestPlantedArrivalCount (V:=V) W))
      (T.state.queue.current=[] ∧ w=0 ∧ 0≤cost a) ∨
      ∃ x old k,T.state.queue.current=x::old ∧ 0<w ∧ T.quota=k+1 ∧ k+1<T.state.unseen.card ∧
        (hostHits G x T.state.unseen).card<T.state.unseen.card ∧
        (hostHits G x T.state.unseen).card≤W+2 ∧
        let q : ℝ := ((k:ℝ)+1)/T.state.unseen.card
        let m := (hostHits G x T.state.unseen).card
        h≤(m:ℝ)*q ∧ 8*((m:ℝ)/((T.state.unseen.card:ℝ)-m))+4*m*q^2+((m:ℝ)*q-μ)^2/(2*h)≤cost a) :
    let K := trueComponentKernel G T₀
    let out := fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W
    let L := forestPlantedVisibleKernel (active T₀.state.queue).length W μ hμ
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView K out) [] n).mass)
      (pathLaw L [] n).mass
      (probability (pathLaw K [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr))+√e) := by
  dsimp only
  let K := trueComponentKernel G T₀
  let out := fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W
  let L := forestPlantedVisibleKernel (active T₀.state.queue).length W μ hμ
  change EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView K out) [] n).mass)
    (pathLaw L [] n).mass _
  apply true_raw_cost_visible_TV_on_compatible_histories K out L none cost _ n e he
  intro a ha
  let b := a.map Prod.snd
  have hCompat : a.map Prod.fst = b.map (forestPlantedArrivalCount (V:=V) W) := by
    rw [readCompatible_defines_visible_history out a ha]
    change readHistory out b=b.map _
    induction b with
    | nil => rfl
    | cons x xs ih => simp [readHistory,out,ih]
  change hsq (mapLaw (K b) (forestPlantedArrivalCount (V:=V) W)) (L (a.map Prod.fst))≤cost b
  rw [hCompat]
  rcases hBudget b with hC|hC
  · refine (le_of_eq (hsq_aff _ _)).trans ?_ |>.trans hC
    have h : 0≤aff (mapLaw (K b) (forestPlantedArrivalCount (V:=V) W)) (L (b.map (forestPlantedArrivalCount (V:=V) W))) := by
      unfold aff
      exact sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h]
  · rcases hC with ⟨hEmpty,hZero,hCost⟩|⟨x,old,k,hPop,hw,hk,hPos,hM,hW,hMean,hCost⟩
    · unfold K trueComponentKernel L forestPlantedVisibleKernel
      dsimp only
      rw [ite_eq_right (by simp [hEmpty]),ite_eq_left hZero]
      have H : mapLaw (arrivalPointLaw (V:=V) none) (forestPlantedArrivalCount (V:=V) W)=dummy none := by
        apply eqLaw_of_mass
        funext z
        change (∑ a : Arrival (V:=V),if forestPlantedArrivalCount (V:=V) W a=z then (if a=none then (1:ℝ) else 0) else 0) = _
        have he (a : Arrival (V:=V)) :
            (if forestPlantedArrivalCount (V:=V) W a=z then (if a=none then (1:ℝ) else 0) else 0)=
              if a=none then (if z=none then (1:ℝ) else 0) else 0 := by
          by_cases h : a=none <;> simp [h,forestPlantedArrivalCount,eq_comm]
        simp only [he,sum_ite_eq',mem_univ,ite_true,dummy]
        by_cases hz : z=none <;> simp [hz]
      rw [H,hsq_self]
      exact hCost
    · unfold L forestPlantedVisibleKernel
      rw [ite_eq_right (ne_of_gt hw)]
      exact (forest_planted_fifo_forward_hsq G T₀ b x old hPop k W hk hPos hM hW μ h hμ hh hMean hμh).trans hCost

#print axioms forest_planted_count_tape_tv
#print axioms forest_planted_fifo_width_seen
end
end JSP960.CriticalQuery.FixedSample
