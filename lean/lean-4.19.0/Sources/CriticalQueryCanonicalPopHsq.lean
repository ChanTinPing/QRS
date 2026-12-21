module

public import CriticalQueryCanonicalBits
public import CriticalQueryActualVisibleTV
@[expose] public section

/-!
# The actual canonical pop -> visible marked Hellinger step
The theorem reads the real retained child labels produced by the exact
scheduler and compares them to the independent Poisson color readout.
It is not a comparison of two auxiliary bit experiments.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem canonical_actual_pop_hsq (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U L : Finset V) (hx : x∉L) (bin : V→J)
    (xs : List V) (hn : xs.Nodup) (hxs : xs.toFinset=hostHits G x U)
    (hm : xs.length<U.card) (k : ℕ) (hk : k+1<U.card)
    (slots : J→List V) (hslot : ∀ j,(slots j).toFinset=colorClass bin L j)
    (hslots : ∀ j,(slots j).Nodup) (W : ℕ)
    (p c B : ℝ) (hc : 0≤c)
    (hB : ∀ y∈L,codegreeOff G y x≤B)
    (b : Option J→ℝ) (hb : ∀ i,0≤b i)
    (hbMark : ∀ j,b (some j)=p*c*(slots j).length)
    (h : ℝ) (hh : 0<h) (haNone : h≤
      (bucketSize (fun j : Fin xs.length=>actualNeighborColor G x L bin (xs.get j)) none:ℝ)*
      (((k:ℝ)+1)/U.card)) (hbNone : h≤b none) :
    let q : ℝ := ((k:ℝ)+1)/U.card
    let col := fun i : Fin xs.length=>actualNeighborColor G x L bin (xs.get i)
    let liveBill := q*(∑ j : J,|weight (fun y=>codegreeOff G y x) (slots j)-c*(slots j).length|) +
      |q-p| * c*(∑ j : J,((slots j).length:ℝ)) +
      2*q*(((∑ z∈neighbors G x, hitsNat G L z)-(allMarked G x U L).card:ℕ):ℝ)
    let sparseCap := q*(L.card:ℝ)*B+p*c*(∑ j : J,((slots j).length:ℝ))
    hsq (mapLaw (arrivalLaw G (.pop x U (k+1) hk.le))
      (fun z=>markedEval col W (readBits xs (retainedPayload z)))) (poiColors b hb W) ≤
      8*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+4*xs.length*q^2+
      (q*xs.length-(∑ j,b j))^2/h+sparseCap^2/h+2*liveBill := by
  dsimp only
  have hu (z : V) (hz : z∈xs) : z∈hostHits G x U := by
    rw [←hxs]
    exact List.mem_toFinset.mpr hz
  rw [canonical_pop_exact_bit_readout G x U (k+1) hk.le xs hu]
  exact actual_marked_hellinger_bill G x U L hx bin xs hn hxs
    (fun z hz=>(mem_filter.mp (hu z hz)).1) hm k hk slots hslot hslots W p c B hc hB
    b hb hbMark h hh haNone hbNone

#print axioms canonical_actual_pop_hsq
end
end JSP960.CriticalQuery.FixedSample
