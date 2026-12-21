module

public import CriticalQueryActualActiveTail
public import CriticalQueryActualOldTail
public import CriticalQueryCanonicalReplay
@[expose] public section

/-!
# Joint live and historical error budgets on one true FIFO law
Linear active clipping and quadratic old overlap must not be confused.
Both refer to the same canonical sample and same exact observation law;
all exceptions go to one measurable good-trajectory predicate.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem joint_active_old_error (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : V→List (Arrival (V:=V))→Prop) [∀ w,DecidablePred (good w)]
    (B a : ℝ) (hB : 0≤B) (ha : 0≤a)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hRate : ∀ w∈P,∀ hs,good w hs→ActionBudget G w B a (schedule hs))
    (K W M : ℕ) (hK : 0<K) (hs : List (Arrival (V:=V))) (x0 : V)
    (Q bs bl : ℝ) (hQ0 : 0≤Q) (hbs : 0<bs) (hbl : 0<bl)
    (ok : Path (Arrival (V:=V)) K→Prop) (old live : Path (Arrival (V:=V)) K→ℝ)
    (hReal : ∀ tr,ok tr→∃ (S : Finset V) (C : TrueChronology G P S K) (q : ℕ→ℝ),
      S⊆P ∧ (∀ i ≤ K,(active (C.state i).queue).length≤W) ∧
      (∀ w∈P,hitsNat G S w≤M) ∧ (∀ i∈C.popIndices,0≤q i ∧ q i≤Q) ∧
      (∀ i : Fin K,(pathReadAt K hs tr i).2=fifoArrival (C.obs i.val)) ∧
      (∀ w∈P,w∉(C.state K).processed→∀ i : Fin K,good w (pathReadAt K hs tr i).1) ∧
      old tr≤∑ i∈C.popIndices,(q i*(C.oldCount x0 i:ℝ))^2 ∧
      live tr≤Q*(∑ i∈C.popIndices,(C.clippedOvercount x0 i:ℝ))) :
    let p := pathLaw (fun h=>arrivalLaw G (schedule h)) hs K
    probability p (fun tr=>bs+bl<old tr+live tr) ≤
      2*probability p (fun tr=>¬ok tr)+
      (Q^2*((K:ℝ)*B)*((K:ℝ)*(M.choose 3:ℝ)+(P.card:ℝ)*expCoeff ((K:ℝ)*a) 3))/bs+
      (Q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+Q*27*(P.card:ℝ)*(2*(K:ℝ)^2*(W+1))*a^3)/bl := by
  dsimp only
  let p := pathLaw (fun h=>arrivalLaw G (schedule h)) hs K
  have hOld := actual_old_square_tail G P schedule good B a hB ha hCode hRate K M hs x0 Q bs hbs
    ok old (fun tr htr=>by
      obtain ⟨S,C,q,hS,hW,hM,hQ,hO,hG,hc,hl⟩ := hReal tr htr
      exact ⟨S,C,q,hS,hM,hQ,hO,hG,hc⟩)
  have hLive := actual_active_clipping_tail G P schedule good B a hB ha hRate K W M hK hs x0 Q bl hQ0 hbl
    ok live (fun tr htr=>by
      obtain ⟨S,C,q,hS,hW,hM,hQ,hO,hG,hc,hl⟩ := hReal tr htr
      exact ⟨S,C,hS,hW,hM,hO,hG,hl⟩)
  have hUnion := probability_union_le p (fun tr=>bs<old tr) (fun tr=>bl<live tr)
  have hIncl : ∀ tr,bs+bl<old tr+live tr→bs<old tr ∨ bl<live tr := by
    intro tr ht
    by_contra! hn
    linarith [hn.1,hn.2]
  have h := (probability_mono p _ _ hIncl).trans hUnion
  linarith

#print axioms joint_active_old_error
end
end JSP960.CriticalQuery.FixedSample
