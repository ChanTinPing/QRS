module

public import CriticalQueryReducedPieceNormalization
@[expose] public section

/-! The pointwise physical law is dominated by a constant times an
actual normalized product of independent short tree pieces. The bound
therefore remains useful after summing over arbitrary hidden Steiner
labels; one pays only the isolated marked coordinates needed later. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem actual_reduced_piece_product_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (F : AbstractOrdinalFIFO) (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (m : J→ℕ) (pos : (b : J)→Fin (m b)→ℕ)
    (Src : (b : J)→∀ i,ReducedStencilSource F (pos b) i)
    (hMono : ∀ b,StrictMono (pos b))
    (hMix : ∀ b i,match Src b i with
      | .mixed s _ _ => (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1
      | _ => True)
    (hUnique : ∀ b b' i j k,(Src b i).touches k→(Src b' j).touches k→
      (⟨b,i⟩ : Sigma (fun b=>Fin (m b)))=⟨b',j⟩)
    (hWaiting : ∀ b i,(chronologicalOrderedBirths h).length≤
      match Src b i with
      | .root _ => pos b i
      | .short j _ _ => pos b j
      | .mixed _ path _ => path.vertex 0)
    (hEnd : ∀ b i,pos b i<F.known)
    (v : (b : J)→Fin (m b)→V) :
    letI : Nonempty V := ⟨d⟩
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    let P := ordinaryNeighborLaw G Wh.nonemptyRow
    let R := fun b=> shortPieceLaw d (uniformFinite V) P (fun i=>(Src b i).parentIndex)
      (reduced_piece_local_earlier m pos b (hMono b) Src)
    (mapLaw Q (fun z b i=>(labels z).getD (pos b i) d)).mass v≤
      (∏ b,∏ i,(Src b i).multiplier)*(independentPieceLaws R).mass v := by
  let : Nonempty V := ⟨d⟩
  dsimp only
  let p := fun w : Sigma (fun b=>Fin (m b))=>pos w.1 w.2
  let c : (w : Sigma (fun b=>Fin (m b)))→ReducedStencilSource F p w := by
    intro w
    rcases w with ⟨b,i⟩
    exact (Src b i).intoSigma pos b i
  let P := ordinaryNeighborLaw G Wh.nonemptyRow
  let R := fun b=>shortPieceLaw d (uniformFinite V) P (fun i=>(Src b i).parentIndex)
    (reduced_piece_local_earlier m pos b (hMono b) Src)
  have hN : ∀ i j k,(c i).touches k→(c j).touches k→i=j := by
    rintro ⟨b,i⟩ ⟨b',j⟩ k hi hj
    have hI : (Src b i).touches k := by
      dsimp only [c] at hi
      cases hiS : Src b i <;> simpa only [hiS,ReducedStencilSource.intoSigma,
        ReducedStencilSource.touches] using hi
    have hJ : (Src b' j).touches k := by
      dsimp only [c] at hj
      cases hjS : Src b' j <;> simpa only [hjS,ReducedStencilSource.intoSigma,
        ReducedStencilSource.touches] using hj
    exact hUnique b b' i j k hI hJ
  have hMix' (i : Sigma (fun b=>Fin (m b))) :
      match c i with
      | .mixed s _ _ => (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1
      | _ => True := by
    rcases i with ⟨b,i⟩
    have H := hMix b i
    dsimp only [c]
    cases hS : Src b i with
    | root _ => simp only [ReducedStencilSource.intoSigma]
    | mixed _ _ _ => simpa only [hS,ReducedStencilSource.intoSigma] using H
    | short _ _ _ => simp only [ReducedStencilSource.intoSigma]

  have hWait (i : Sigma (fun b=>Fin (m b))) :
      (chronologicalOrderedBirths h).length≤match c i with
      | .root _ => p i
      | .short j _ _ => p j
      | .mixed _ path _ => path.vertex 0 := by
    rcases i with ⟨b,i⟩
    have H := hWaiting b i
    dsimp only [c,p]
    cases hS : Src b i <;> simpa only [hS,ReducedStencilSource.intoSigma] using H
  have H := actual_reduced_stencil_atom_upper G Wh T W d h n a hL hLen hAct hHalfRoot hHalfChild
    p F hF c (fun i=>by
      have hm := hMix' i
      cases ci : c i with
      | root _ => simp only
      | mixed _ _ _ => simpa only [ci] using hm
      | short _ _ _ => simp only)

    hN (fun i=>by
      have hw := hWait i
      cases ci : c i <;> simp only [ci] at hw ⊢
      all_goals exact hw)
    (fun i=>hEnd i.1 i.2) (fun i=>v i.1 i.2)
  dsimp only at H
  let Q := orderedFixedReferenceCounts G T W n h a
  let labs := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
  have hE : (fun z=>(fun b i=>(labs z).getD (pos b i) d)=v)=
      (fun z=>∀ w : Sigma (fun b=>Fin (m b)),(labs z).getD (p w) d=v w.1 w.2) := by
    funext u
    apply propext
    constructor
    · intro he w
      exact congrFun (congrFun he w.1) w.2
    · intro he
      funext b i
      exact he ⟨b,i⟩
  have hMass : (mapLaw Q (fun z b i=>(labs z).getD (pos b i) d)).mass v=
      probability Q (fun z=>(fun b i=>(labs z).getD (pos b i) d)=v) := by
    unfold mapLaw pushMass probability
    apply sum_congr rfl
    intro z _
    by_cases hz : (fun b i=>(labs z).getD (pos b i) d)=v <;> simp
  change (mapLaw Q (fun z b i=>(labs z).getD (pos b i) d)).mass v≤_
  rw [hMass,hE]
  apply H.trans_eq
  rw [Fintype.prod_sigma]
  change (∏ b,∏ i,((Src b i).intoSigma pos b i).weight P (fun w=>v w.1 w.2))=
    (∏ b,∏ i,(Src b i).multiplier)*(independentPieceLaws R).mass v
  simp_rw [reduced_source_sigma_weight_with_local_roster pos _ _ Src P v,prod_mul_distrib]
  rfl

#print axioms actual_reduced_piece_product_domination
end
end JSP960.CriticalQuery.FixedSample
