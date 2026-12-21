module

public import CriticalQueryTrueResidualForestNativeCorePlantedVisible
public import CriticalQueryCanonicalPositive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedEagerAnswer (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) : Arrival (V:=V) :=
  match T.state.queue.current with
  | [] => none
  | x::_ => some (.inl (S∩hostHits G x T.state.unseen))

def forestPlantedEagerTape (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) : (n : ℕ)→Path (Arrival (V:=V)) n
  | 0 => PUnit.unit
  | n+1 =>
    let a := forestPlantedEagerAnswer G T S
    (a,forestPlantedEagerTape G (canonicalAdvance G T a) S n)

omit [Fintype V] in
theorem canonicalHistory_append_seed (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (a : Arrival (V:=V)) (h : List (Arrival (V:=V))) :
    canonicalHistory G T (h++[a])=canonicalHistory G (canonicalAdvance G T a) h := by
  induction h with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,canonicalHistory,ih]

theorem forest_planted_component_path_reset (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (a : Arrival (V:=V)) (h : List (Arrival (V:=V))) (n : ℕ) :
    pathLaw (trueComponentKernel G T) (h++[a]) n =
      pathLaw (trueComponentKernel G (canonicalAdvance G T a)) h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have he : trueComponentKernel G T (h++[a]) =
        trueComponentKernel G (canonicalAdvance G T a) h := by
      unfold trueComponentKernel
      rw [canonicalHistory_append_seed]
    rw [pathLaw,pathLaw,he]
    congr 1
    funext b
    exact ih (b::h)

omit [Fintype V] in
theorem forest_planted_answer_unseen (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S S' : Finset V) (hS : S∩T.state.unseen=S'∩T.state.unseen) :
    forestPlantedEagerAnswer G T S=forestPlantedEagerAnswer G T S' := by
  unfold forestPlantedEagerAnswer
  cases hQ : T.state.queue.current with
  | nil => rfl
  | cons x old =>
    have hh (R : Finset V) : R∩hostHits G x T.state.unseen=(R∩T.state.unseen)∩hostHits G x T.state.unseen := by
      ext z; simp only [hostHits,mem_inter,mem_filter]; tauto
    simp only [hQ,hh S,hh S',hS]

omit [Fintype V] in
theorem canonicalAdvance_unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (R : Arrival (V:=V)) : (canonicalAdvance G T R).state.unseen⊆T.state.unseen := by
  unfold canonicalAdvance
  split <;> try exact Subset.rfl
  all_goals split <;> first | exact Subset.rfl | exact erase_subset _ _ | exact sdiff_subset

omit [Fintype V] in
theorem forest_planted_eager_unseen (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S S' : Finset V) (hS : S∩T.state.unseen=S'∩T.state.unseen)
    (n : ℕ) : forestPlantedEagerTape G T S n=forestPlantedEagerTape G T S' n := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    have H := forest_planted_answer_unseen G T S S' hS
    dsimp only [forestPlantedEagerTape]
    rw [H]
    congr 1
    apply ih
    let U := (canonicalAdvance G T (forestPlantedEagerAnswer G T S')).state.unseen
    have hs : U⊆T.state.unseen := canonicalAdvance_unseen_subset G T _
    have he (R : Finset V) : R∩U=(R∩T.state.unseen)∩U := by rw [inter_assoc,inter_eq_right.mpr hs]
    change S∩U=S'∩U
    rw [he S,he S',hS]

theorem forest_planted_eager_answer_law (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) :
    mapLaw (retainedSliceLaw T.state.unseen T.quota T.valid) (forestPlantedEagerAnswer G T) =
      trueComponentKernel G T [] := by
  classical
  cases hQ : T.state.queue.current with
  | nil =>
    simp only [trueComponentKernel,canonicalHistory,hQ,ne_eq,not_true_eq_false,if_false]
    apply eqLaw_of_mass
    funext z
    change (∑ S : Finset V,if forestPlantedEagerAnswer G T S=z then
      (retainedSliceLaw T.state.unseen T.quota T.valid).mass S else 0) = _
    simp only [forestPlantedEagerAnswer,hQ,arrivalPointLaw]
    by_cases h : z=none
    · simp only [h,if_true,(retainedSliceLaw T.state.unseen T.quota T.valid).total]
    · simp [h,ne_comm]
  | cons x old =>
    simp only [trueComponentKernel,canonicalHistory,hQ,List.cons_ne_nil,ne_eq,List.cons_ne_nil,not_false_eq_true,if_true,canonicalArrival,arrivalLaw,trueReadSubset,
      map_comp_law,Function.comp_def]
    congr 1
    funext S
    simp [forestPlantedEagerAnswer,hQ]

theorem forest_planted_eager_full_law (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) :
    mapLaw (retainedSliceLaw T.state.unseen T.quota T.valid) (fun S=>forestPlantedEagerTape G T S n) =
      pathLaw (trueComponentKernel G T) [] n := by
  classical
  induction n generalizing T with
  | zero =>
    apply eqLaw_of_mass
    funext w
    cases w
    change (∑ S : Finset V,if forestPlantedEagerTape G T S 0=PUnit.unit then
      (retainedSliceLaw T.state.unseen T.quota T.valid).mass S else 0)=1
    simp [forestPlantedEagerTape,(retainedSliceLaw T.state.unseen T.quota T.valid).total]
  | succ n ih =>
    apply eqLaw_of_mass
    funext w
    let a := w.1
    let b := w.2
    let U := T.state.unseen
    let k := T.quota
    let P := retainedSliceLaw U k T.valid
    let T' := canonicalAdvance G T a
    let f := fun S=>if forestPlantedEagerTape G T' S n=b then (1:ℝ) else 0
    have hMass (j : ℕ) (C : CanonicalCursor V) (u : Path (Arrival (V:=V)) j) :
        (mapLaw (retainedSliceLaw C.state.unseen C.quota C.valid) (fun S=>forestPlantedEagerTape G C S j)).mass u
        = sliceMean C.state.unseen C.quota (fun S=>if forestPlantedEagerTape G C S j=u then 1 else 0) := by
      rw [←pathMean_sliceLaw _ _ C.valid]
      unfold pathMean
      simp only [mul_ite,mul_one,mul_zero]
      rfl
    rw [hMass]
    change sliceMean U k (fun S=>if forestPlantedEagerTape G T S (n+1)=w then (1:ℝ) else 0)=
        (trueComponentKernel G T []).mass a*(pathLaw (trueComponentKernel G T) [a] n).mass b
    rw [show [a]=[]++[a] from rfl,forest_planted_component_path_reset,←ih T',hMass]
    have hInd (S : Finset V) :
        (if forestPlantedEagerTape G T S (n+1)=w then (1:ℝ) else 0) =
        if forestPlantedEagerAnswer G T S=a then f S else 0 := by
      change (if (forestPlantedEagerAnswer G T S,forestPlantedEagerTape G
        (canonicalAdvance G T (forestPlantedEagerAnswer G T S)) S n)=w then (1:ℝ) else 0)=_
      rcases w with ⟨c,d⟩
      by_cases h : forestPlantedEagerAnswer G T S=a
      · rw [if_pos h]
        simp [h,f,a,b,T']
      · have hc : forestPlantedEagerAnswer G T S≠c := h
        simp [h,hc]
    simp_rw [hInd]
    by_cases hp : 0<(trueComponentKernel G T []).mass a
    · cases hQ : T.state.queue.current with
      | nil =>
        have hp' : 0<(arrivalPointLaw (V:=V) none).mass a := by
          simpa only [trueComponentKernel,canonicalHistory,hQ,ne_eq,not_true_eq_false,if_false] using hp
        have ha : a=none := by
          change 0 < (if a=none then (1:ℝ) else 0) at hp'
          by_cases hc : a=none
          · exact hc
          · rw [if_neg hc] at hp'
            linarith
        have hT' : T'=T := by simp [T',canonicalAdvance,hQ,ha]
        simp only [trueComponentKernel,canonicalHistory,hQ,ne_eq,not_true_eq_false,if_false,arrivalPointLaw,
          ha,if_true,one_mul,forestPlantedEagerAnswer,hT',f]
        rfl
      | cons x old =>
        let B := hostHits G x U
        have hPop : trueComponentKernel G T []=arrivalLaw G (.pop x U k T.valid) := by
          simp only [trueComponentKernel,canonicalHistory,hQ,List.cons_ne_nil,ne_eq,List.cons_ne_nil,not_false_eq_true,if_true,canonicalArrival,U,k]
        obtain ⟨S,hS,ha⟩ := pop_payload_positive G x U k T.valid a (hPop ▸ hp)
        let H := S∩B
        have hBU : B⊆U := filter_subset _ _
        obtain ⟨hSU,hSZ⟩ := mem_powersetCard.mp hS
        have hHB : H⊆B := inter_subset_right
        have hHK : H.card≤k := hSZ ▸ card_le_card inter_subset_left
        have hRest : k-H.card≤(U\B).card := by
          have H₀ := intersection_quota_batch S U B hBU
          rw [inter_eq_left.mpr hSU,hSZ] at H₀
          rw [←H₀]
          exact card_le_card inter_subset_right
        have hA : a=some (.inl H) := ha
        have hT' : T'.state.unseen=U\B ∧ T'.quota=k-H.card := by
          simp [T',canonicalAdvance,hQ,hA,hHB,hHK,hRest,U,k,B,H,actualPop]
        have hF (S₀ : Finset V) : f S₀=f (S₀\B) := by
          unfold f
          have hIntersect : S₀∩T'.state.unseen=(S₀\B)∩T'.state.unseen := by
            rw [hT'.1]
            ext z
            simp only [mem_inter,mem_sdiff]
            tauto
          rw [forest_planted_eager_unseen G T' S₀ (S₀\B) hIntersect]
        have hE (S₀ : Finset V) : forestPlantedEagerAnswer G T S₀=a ↔ S₀∩B=H := by
          simp [forestPlantedEagerAnswer,hQ,hA,B,U]
        have hInt : (fun Y=>if forestPlantedEagerAnswer G T Y=a then f Y else 0) =
            (fun Y=>if Y∩B=H then f (Y\B) else 0) := by
          funext Y
          simp only [hE]
          rw [hF Y]
        rw [hInt]
        rw [sliceMean_batch U B H k hBU hHB hHK T.valid hRest,hPop,hA,canonical_pop_mass G x U H k
          T.valid hHB hHK hRest,hT'.1,hT'.2]
    · have hz : (trueComponentKernel G T []).mass a=0 :=
        le_antisymm (le_of_not_gt hp) ((trueComponentKernel G T []).nonneg a)
      rw [hz,zero_mul]
      have hNone (S : Finset V) (hS : S∈U.powersetCard k) :
          forestPlantedEagerAnswer G T S≠a := by
        intro h
        rw [←forest_planted_eager_answer_law G T] at hz
        change (∑ X : Finset V,if forestPlantedEagerAnswer G T X=a then P.mass X else 0)=0 at hz
        have hpS : 0<P.mass S := by
          change 0 < (if S∈U.powersetCard k then 1/((U.powersetCard k).card:ℝ) else 0)
          rw [if_pos hS]
          have H : 0<(U.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos T.valid
          positivity
        have hOne := single_le_sum (f:=fun X=>if forestPlantedEagerAnswer G T X=a then P.mass X else 0)
          (s:=univ) (fun X _=>by dsimp only; split <;> simp [P.nonneg]) (mem_univ S)
        dsimp only at hOne
        rw [if_pos h,hz] at hOne
        linarith only [hOne,hpS]
      unfold sliceMean
      rw [sum_eq_zero (fun S hS=>if_neg (hNone S hS)),zero_div]

#print axioms forest_planted_eager_full_law
#print axioms forest_planted_eager_unseen
end
end JSP960.CriticalQuery.FixedSample
