module

public import CriticalQueryRareActiveTail
public import CriticalQueryActualClippingBill
public import CriticalQueryActualTraceRead
@[expose] public section

/-!
# True finite active-clipping tail, ready for the exploration Hellinger bill
The only interface to the chosen actual scheduler is that its observed
payloads are those of its valid FIFO chronology and its predictable
guards stay on along good paths for centers not yet processed.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_active_clipping_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : V→List (Arrival (V:=V))→Prop) [∀ w,DecidablePred (good w)]
    (B a : ℝ) (hB : 0≤B) (ha : 0≤a)
    (hRate : ∀ w∈P, ∀ hs,good w hs→ActionBudget G w B a (schedule hs))
    (K W M : ℕ) (hK : 0<K) (hs : List (Arrival (V:=V))) (x0 : V)
    (q b : ℝ) (hq : 0≤q) (hb : 0<b)
    (ok : Path (Arrival (V:=V)) K→Prop) (err : Path (Arrival (V:=V)) K→ℝ)
    (hreal : ∀ tr,ok tr → ∃ (S : Finset V) (C : TrueChronology G P S K),
       S⊆P ∧ (∀ i ≤ K,(active (C.state i).queue).length≤W) ∧
       (∀ w∈P,hitsNat G S w≤M) ∧
       (∀ i : Fin K,(pathReadAt K hs tr i).2=fifoArrival (C.obs i.val)) ∧
       (∀ w∈P,w∉(C.state K).processed→∀ i : Fin K,good w (pathReadAt K hs tr i).1) ∧
       err tr≤q*(∑ i∈C.popIndices,(C.clippedOvercount x0 i:ℝ))) :
    probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>b<err tr) ≤
      probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>¬ok tr)+
        (q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+q*27*(P.card:ℝ)*(2*(K:ℝ)^2*(W+1))*a^3)/b := by
  apply rare_active_tail_from_good G P schedule good B a hB ha hRate K W M hs q b hq hb ok err
  intro tr htr
  obtain ⟨S,C,hS,hW,hM,hO,hG,hE⟩ := hreal tr htr
  have hBirth (w : V) (hw : w∈P) (hD : w∉(C.state K).processed) (i : Fin K) :
      (hostHits G w (C.births i.val)).card =
        birthsOnPath (stoppedArrivals G w (good w)) K hs tr i :=
    (trace_birth_count G w K hs tr (good w) i (C.obs i.val) (hO i) (hG w hw hD i)).symm
  have hQ := C.true_path_clipping_bill hS hK W M hW hM x0 (fun w=>stoppedArrivals G w (good w))
    hs tr hBirth
  calc
    _ ≤ _ := hE
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ hq
    _ = _ := by ring

#print axioms actual_active_clipping_tail
end
end JSP960.CriticalQuery.FixedSample
