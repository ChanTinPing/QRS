module

public import CriticalQueryTrueMarkBuckets
public import CriticalQueryActualTwoMarked
public import CriticalQueryActualTotalSquare
@[expose] public section

/-!
# Genuine clipped-product step: source rates, signed and rare budgets
The large coordinate uses the square of the total-offspring discrepancy
and only the square of a deterministic sparse mark cap. Cumulative
signed bins themselves are paid once in absolute value.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem actual_mark_bucket_mass_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U L : Finset V) (hx : x∉L) (bin : V→J) (xs : List V)
    (hn : xs.Nodup) (hxs : xs.toFinset=hostHits G x U) (B : ℝ)
    (hB : ∀ y∈L,codegreeOff G y x≤B) (q : ℝ) (hq : 0≤q) :
    let col := fun i : Fin xs.length=>actualNeighborColor G x L bin (xs.get i)
    (∑ j : J, (bucketSize col (some j):ℝ)*q)≤q*(L.card:ℝ)*B := by
  dsimp only
  have he (j : J) :
      bucketSize (fun i : Fin xs.length=>actualNeighborColor G x L bin (xs.get i)) (some j)=
        (singleMarked G x U L bin j).card := by
    rw [bucketSize_of_queryList _ hn,hxs,actual_color_singleMarked]
  simp_rw [he]
  rw [←sum_mul,← Nat.cast_sum,singleMarked_sum]
  have hSub : ((hostHits G x U).filter (fun z=>(hostHits G z L).card=1))⊆allMarked G x U L := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1,by change 1≤(hostHits G z L).card; rw [h2]⟩
  have hA := ((Nat.cast_le (α:=ℝ)).2 (card_le_card hSub)).trans
    (allMarked_card_le_codegree G x U L hx B hB)
  nlinarith [mul_le_mul_of_nonneg_right hA hq]

theorem actual_marked_hellinger_bill (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U L : Finset V) (hx : x∉L) (bin : V→J)
    (xs : List V) (hn : xs.Nodup) (hxs : xs.toFinset=hostHits G x U)
    (hsub : ∀ z∈xs,z∈U) (hm : xs.length<U.card) (k : ℕ) (hk : k+1<U.card)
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
    hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval col W)) (poiColors b hb W) ≤
      8*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+4*xs.length*q^2+
      (q*xs.length-(∑ j,b j))^2/h+sparseCap^2/h+2*liveBill := by
  dsimp only
  let q : ℝ := ((k:ℝ)+1)/U.card
  let col := fun i : Fin xs.length=>actualNeighborColor G x L bin (xs.get i)
  let a := fun i : Option J => (bucketSize col i:ℝ)*q
  let cap := q*(L.card:ℝ)*B+p*c*(∑ j : J,((slots j).length:ℝ))
  have hq : 0≤q := by dsimp [q]; positivity
  have hab := real_marked_batch_ideal U k xs hn hsub hm hk col W b hb h hh haNone hbNone
  dsimp only at hab
  have hcap1 := actual_mark_bucket_mass_cap G x U L hx bin xs hn hxs B hB q hq
  have hcap2 : (∑ j : J,b (some j))=p*c*(∑ j : J,((slots j).length:ℝ)) := by simp_rw [hbMark,mul_sum]
  have hmass (j : J) : |a (some j)-b (some j)|≤a (some j)+b (some j) := by
    have ha : 0≤a (some j) := by dsimp [a]; positivity
    simpa only [abs_of_nonneg ha,abs_of_nonneg (hb (some j))] using abs_sub (a (some j)) (b (some j))
  have hL1 : (∑ j : J,|a (some j)-b (some j)|)≤cap := by
    have hL := sum_le_sum (s:=(univ : Finset J)) (fun j _=>hmass j)
    rw [sum_add_distrib,hcap2] at hL
    exact hL.trans (add_le_add_right hcap1 _)
  have ha : (∑ i,a i)=q*xs.length := by
    unfold a
    rw [←sum_mul,←Nat.cast_sum,bucketSize_sum]
    ring
  have hs := unmarked_square_separate a b
  rw [ha] at hs
  have hsqL := pow_le_pow_left₀ (sum_nonneg (fun j _=>abs_nonneg (a (some j)-b (some j)))) hL1 2
  have hRate := actual_poisson_bucket_mark_rate_budget G x U L hx bin slots hslot hslots (k+1) hk.le p c hc xs hn hxs
  dsimp only at hRate
  simp only [Nat.cast_add,Nat.cast_one,← hbMark] at hRate
  change hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval col W)) (poiColors b hb W) ≤
      8*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+4*xs.length*q^2+
      (q*xs.length-(∑ j,b j))^2/h+cap^2/h+_ 
  have hSqu := div_le_div_of_nonneg_right (hs.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hsqL (by norm_num)) _)) (show 0≤4*h by positivity)
  have hSqu' : (a none-b none)^2/(4*h)≤
      (q*xs.length-(∑ j,b j))^2/(2*h)+cap^2/(2*h) := hSqu.trans_eq (by ring)
  have hA := hab.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hSqu' hRate) (by norm_num)) _)
  apply hA.trans_eq
  simp only [q,allMarked,hitsNat]
  ring

#print axioms actual_marked_hellinger_bill
end
end JSP960.CriticalQuery.FixedSample
