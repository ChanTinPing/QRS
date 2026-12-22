module

public import CriticalQueryTrueResidualForestNativeCoreClosedCensus
public import CriticalQueryPhysicalIntegerReadout
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedCountReference (W : ℕ) (μ : ℝ) (hμ : 0≤μ) : FiniteLaw (Fin (W+3)) :=
  mapLaw (poiColors (fun _ : Option Empty=>μ) (fun _=>hμ) W) (decodeUncoloredCount W)

theorem forest_planted_exact_count_hsq (U : Finset V) (k : ℕ)
    (xs : List V) (hn : xs.Nodup) (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (W : ℕ) (hW : xs.length≤W+2) (μ h : ℝ) (hμ : 0≤μ) (h0 : 0<h)
    (hMean : h≤(xs.length:ℝ)*(((k:ℝ)+1)/U.card)) (hμh : h≤μ) :
    let q : ℝ := ((k:ℝ)+1)/U.card
    hsq (mapLaw (trueReadSubset U (k+1) hk.le xs.toFinset) (offspringCountWindow W))
      (forestPlantedCountReference W μ hμ)≤
      8*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+4*xs.length*q^2+
        ((xs.length:ℝ)*q-μ)^2/(2*h) := by
  dsimp only
  rw [physical_integer_count_readout U (k+1) xs hk.le hn W hW]
  exact (hsq_mapLaw _ _ (decodeUncoloredCount W)).trans
    (forest_planted_count_hellinger U k xs hn hu hm hk W μ h hμ h0 hMean hμh)

def forestPlantedArrivalCount (W : ℕ) (z : Arrival (V:=V)) : Option (Fin (W+3)) :=
  match z with
  | some (.inl H) => some (offspringCountWindow W H)
  | _ => none

theorem forest_planted_fifo_forward_hsq (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (a : List (Arrival (V:=V))) (x : V) (old : List V)
    (hPop : (canonicalHistory G T₀ a).state.queue.current=x::old)
    (k W : ℕ) (hk : (canonicalHistory G T₀ a).quota=k+1)
    (hPos : k+1<(canonicalHistory G T₀ a).state.unseen.card)
    (hLess : (hostHits G x (canonicalHistory G T₀ a).state.unseen).card <
      (canonicalHistory G T₀ a).state.unseen.card)
    (hW : (hostHits G x (canonicalHistory G T₀ a).state.unseen).card≤W+2)
    (μ h : ℝ) (hμ : 0≤μ) (h0 : 0<h)
    (hMean : h≤((hostHits G x (canonicalHistory G T₀ a).state.unseen).card:ℝ)*
      (((k:ℝ)+1)/(canonicalHistory G T₀ a).state.unseen.card)) (hμh : h≤μ) :
    let U := (canonicalHistory G T₀ a).state.unseen
    let m := (hostHits G x U).card
    let q : ℝ := ((k:ℝ)+1)/U.card
    hsq (mapLaw (trueComponentKernel G T₀ a) (forestPlantedArrivalCount W))
      (mapLaw (forestPlantedCountReference W μ hμ) some)≤
      8*((m:ℝ)/((U.card:ℝ)-m))+4*m*q^2+((m:ℝ)*q-μ)^2/(2*h) := by
  dsimp only
  let T := canonicalHistory G T₀ a
  let U := T.state.unseen
  let F := hostHits G x U
  have hArr : canonicalArrival T = .pop x U (k+1) hPos.le := by
    change T.quota=k+1 at hk
    have hs : T.state.queue.current=x::old := hPop
    unfold canonicalArrival
    rw [hs]
    change ArrivalAction.pop x U T.quota T.valid = _
    exact congrArg (fun t : {n // n≤U.card}=>ArrivalAction.pop x U t.val t.property) (show (⟨T.quota,T.valid⟩ : {n // n≤U.card})=⟨k+1,hPos.le⟩ from Subtype.ext hk)
  have hP : trueComponentKernel G T₀ a = mapLaw (trueReadSubset U (k+1) hPos.le F) (fun H=>some (.inl H)) := by
    unfold trueComponentKernel
    change (if T.state.queue.current≠[] then arrivalLaw G (canonicalArrival T) else arrivalPointLaw none) = _
    rw [ite_eq_left (by simp [T,hPop]),hArr]
    rfl
  rw [hP,map_comp_law]
  have he : (forestPlantedArrivalCount W ∘ fun H : Finset V=>some (.inl H)) =
      some ∘ offspringCountWindow W := rfl
  rw [he,←map_comp_law]
  refine (hsq_mapLaw _ _ some).trans ?_
  let xs := F.toList
  have hX : xs.toFinset=F := toList_toFinset _
  have hlen : xs.length=F.card := length_toList _
  have H := forest_planted_exact_count_hsq U k xs (nodup_toList _) (fun z hz=>by
      have hzF : z∈F := by simpa [xs] using hz
      exact (filter_subset (G.Adj x) U) hzF)
    (by simpa [hlen] using hLess) hPos W (by simpa [hlen] using hW)
    μ h hμ h0 (by simpa [hlen] using hMean) hμh
  dsimp only at H
  simpa only [hX,hlen,U,F,T] using H

#print axioms forest_planted_fifo_forward_hsq
end
end JSP960.CriticalQuery.FixedSample
