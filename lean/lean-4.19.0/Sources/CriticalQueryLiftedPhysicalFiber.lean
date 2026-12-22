module

public import CriticalQueryCanonicalIntegerLift
public import CriticalQueryPhysicalCountLift
@[expose] public section

/-! The literal count tag of the genuine canonical row has the physical
uniform fresh-label slice as its latent kernel when the specified count
is feasible. This applies to the proposed lift even if its count law
is different, and only after exposing the current count, not its future. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def integerTaggedArrivalLaw (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (act : ArrivalAction V) : FiniteLaw (IntegerAction W×Arrival (V:=V)) :=
  mapLaw (arrivalLaw G act) (fun z=>(integerArrival W z,z))

theorem integer_child_fiber_physical
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (m : Fin (W+3))
    (hCap : (hostHits G x U).card≤W+2) (hmB : m.val≤(hostHits G x U).card)
    (hmk : m.val≤k) (hR : k-m.val≤(U\hostHits G x U).card) :
    fiberUpdate (integerTaggedArrivalLaw G W (.pop x U k hk)) none (some m)=
      mapLaw (retainedSliceLaw (hostHits G x U) m.val hmB) (fun C=>some (.inl C)) := by
  classical
  let B := hostHits G x U
  let J := integerTaggedArrivalLaw G W (.pop x U k hk)
  let P := mapLaw (retainedSliceLaw B m.val hmB) (fun C=>some (Sum.inl C : Finset V ⊕ V))
  let w : ℝ := (((B.powersetCard m.val).card:ℝ)*(((U\B).powersetCard (k-m.val)).card:ℝ)/(U.powersetCard k).card)
  have hw : 0<w := by
    have hB : 0<(B.powersetCard m.val).card := by rw [card_powersetCard]; exact Nat.choose_pos hmB
    have hC : 0<((U\B).powersetCard (k-m.val)).card := by rw [card_powersetCard]; exact Nat.choose_pos hR
    have hD : 0<(U.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos hk
    dsimp [w]
    positivity
  have hF (q : Arrival (V:=V)→ℝ) :
      pathMean J (fun z=>if z.1=some m then q z.2 else 0)=w*pathMean P q := by
    unfold J integerTaggedArrivalLaw arrivalLaw P trueReadSubset
    simp only [pathMean_mapLaw,Function.comp_def,pathMean_sliceLaw]
    have he (S : Finset V) : integerArrival W (some (.inl (S∩B)))=some m ↔ (S∩B).card=m.val := by
      simp only [integerArrival,Option.some.injEq,Fin.ext_iff,offspringCountWindow]
      rw [Nat.min_eq_right ((card_le_card inter_subset_right).trans hCap)]
    change sliceMean U k (fun S=>if integerArrival W (some (.inl (S∩B)))=some m
      then q (some (.inl (S∩B))) else 0)=w*sliceMean B m.val (fun C=>q (some (.inl C)))
    simp_rw [he]
    have HH := true_read_exact_count_factor U B k m.val hk (filter_subset _ _) hmB hmk hR
      (fun C=>q (some (.inl C)))
    simpa only [trueReadSubset,pathMean_mapLaw,Function.comp_def,pathMean_sliceLaw,w] using HH
  have hMass : (mapLaw J Prod.fst).mass (some m)=w := by
    have ht := hF (fun _=>1)
    have he : pathMean P (fun _=>1)=1 := by
      simp only [pathMean,mul_one,FiniteLaw.total]
    rw [he,mul_one] at ht
    change (∑ z,if z.1=some m then J.mass z else 0)=w
    simpa only [pathMean,mul_ite,mul_one,mul_zero] using ht
  change fiberUpdate J none (some m)=P
  apply finite_law_eq_of_path_means
  intro q
  have hh := hF q
  have he : pathMean J (fun z=>if z.1=some m then q z.2 else 0)=
      (mapLaw J Prod.fst).mass (some m)*pathMean (fiberUpdate J none (some m)) q := by
    calc
      _=pathMean (join (mapLaw J Prod.fst) (fiberUpdate J none))
          (fun z=>if z.1=some m then q z.2 else 0) := by rw [join_fiberUpdate]
      _=_ := by
        rw [pathMean_join_exact,sum_eq_single (some m)]
        · simp [pathMean]
        · intro a _ ha
          simp [pathMean,ha]
        · simp
  rw [he,hMass] at hh
  exact mul_left_cancel₀ hw.ne' hh

theorem integer_root_fiber_physical (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (U : Finset V) (hU : U.Nonempty) :
    fiberUpdate (integerTaggedArrivalLaw G W (.root U hU)) none none=
      arrivalLaw G (.root U hU) := by
  classical
  let P := arrivalLaw G (.root U hU)
  let Q := integerTaggedArrivalLaw G W (.root U hU)
  have he : Q=mapLaw P (fun z=>(none,z)) := by
    unfold P Q integerTaggedArrivalLaw arrivalLaw
    rw [map_comp_law,map_comp_law]
    rfl
  have hMass : (mapLaw Q Prod.fst).mass none=1 := by
    rw [he,map_comp_law]
    simp [mapLaw,pushMass,Function.comp_def,FiniteLaw.total]
  apply eqLaw_of_mass
  funext z
  change (fiberUpdate Q none none).mass z=P.mass z
  have h0 : (mapLaw Q Prod.fst).mass (none : IntegerAction W)≠0 := by rw [hMass]; norm_num
  rw [fiberUpdate,dite_eq_right h0]
  change Q.mass (none,z)/(mapLaw Q Prod.fst).mass none=P.mass z
  rw [hMass,div_one,he]
  simp [mapLaw,pushMass]

#print axioms integer_child_fiber_physical
#print axioms integer_root_fiber_physical
end
end JSP960.CriticalQuery.FixedSample

