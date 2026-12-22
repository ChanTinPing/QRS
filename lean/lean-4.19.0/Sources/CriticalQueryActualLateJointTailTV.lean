module

public import CriticalQueryActualLateSevenTermCashOut
public import CriticalQueryActualLatePhysicalWidthTail
public import CriticalQueryActualOldReferenceTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem late_probability_eq_eventmass {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A : X→Prop) [DecidablePred A] : probability P A=eventMass P A := by
  classical
  unfold probability eventMass
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : A x <;> simp [hx]

theorem late_probability_supported_mono {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A B : X→Prop) (h : ∀ x,0<P.mass x → A x → B x) :
    probability P A≤probability P B := by
  classical
  rw [late_probability_eq_eventmass,late_probability_eq_eventmass]
  exact actual_late_event_tail_of_supported_implication P A B h

def terminalLateJointCash (n D r K Δ C B a t b e F Φ L Q J Z O A : ℝ)
    (fixedDebt : ℝ) : ℝ :=
  let p := D/(n-1)
  let U := Z+b*Q+(b*fixedDebt+e)*K+b*(r/n)*√(K*F)+b*J
  K*literalLateRowDeterministicBase n D r Δ C t+
    (14*(2*r/n)^2/a)*(F+O+3*K^2*L+K*latePhysicalSquareCommon p D n K B J A F Φ U)

theorem terminal_late_joint_tail_to_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (hW : Wh.Δ≤W+2) (hCW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D a t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (hA : 0<a) (ht : 0≤t)
    (hb : 0<b) (he : 0≤e)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (hRD : a≤(Wh.r:ℝ)*D/(8*(Fintype.card V:ℝ))) (hDeg : ∀ x,D/2≤degreeReal G x)
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤D/4)
    (hQuota : 2*(Wh.K*(Wh.cap+1))≤Wh.r)
    (hHalf : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V) (hQuarter : 4*Wh.Δ≤Fintype.card V)
    (φ : V→ℝ) (s : ℕ)
    (hPot : ∀ x y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) (codegreeResidual G φ x) s y|≤b)
    (hRem : ∀ x y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] (codegreeResidual G φ x) y|≤e)
    (A : ℝ) (hAlpha : ∀ y,|coeff (fun x=>codegreeOff G x y) φ|≤A)
    (M : ℕ) (δ ℓ : ℝ) (hδ : 0≤δ) (hℓ : 0≤ℓ) (hℓK : ℓ≤(Wh.K:ℝ)) (hK : 0<Wh.K)
    (hCrit : |(Wh.r:ℝ)*(D/((Fintype.card V:ℝ)-1))-1|≤δ)
    (hM : δ≤(M:ℝ)*(D/((Fintype.card V:ℝ)-1)))
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (hChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (F Φ L O Eo Etotal : ℝ) (hF : 0<F) (hΦ : 0<Φ) (hL : 0<L) (hTotal : 0≤Etotal)
    (hOld :
      let T := initCanonical univ Wh.r hr
      let P := pathLaw (orderedLiftKernel G T W
        (cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap
          (literalReferenceRemaining Wh.r))) [] Wh.K
      probability P (fun w=>ordinalCountScriptGood Wh.cap Wh.K [] ((countLabelEquiv Wh.K).symm w).1 ∧
        O<costSum (physicalOldLocalSquare G T W) (finalHistory Wh.K [] w))≤Eo)
    (hCash :
      let n : ℝ := Fintype.card V
      let p := D/(n-1)
      let Y := intervalThreshold ((Wh.cap:ℝ)+1) 1 (Wh.K:ℝ) ℓ
      let Tail := (Wh.r:ℝ)*Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap)
      let Q := 1+2*Y+(M:ℝ)*δ+(Wh.K:ℝ)*Tail
      let J := 1+Y+(Wh.K:ℝ)*(δ+((Wh.K*(Wh.cap+1):ℕ):ℝ)*p+Tail)
      let Z := intervalThreshold ((Wh.cap:ℝ)*b) 1 (Wh.K:ℝ) ℓ
      terminalLateJointCash n D Wh.r Wh.K Wh.Δ Wh.cap Wh.B a t b e F Φ L Q J Z O A
        (actualLateFixedPredictableError n D t Wh.r Wh.K Wh.cap Wh.B)≤Etotal) :
    let n : ℝ := Fintype.card V
    let K := Wh.K
    let T := initCanonical univ Wh.r hr
    let p := D/(n-1)
    let P := pathLaw (orderedLiftKernel G T W
        (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] K
    let S := pathLaw (orderedTrueKernel G T W) [] K
    let H := ((K:ℝ)*(Wh.cap+1))*oneOrdinalScoreFactor m
    let deg := (∑ x,(degreeReal G x-D)^2)/n
    let ph := (∑ x,(φ x-1)^2)/n
    let cf := (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/n)^2)/n
    EventTVBound P.mass S.mass
      (√Etotal+Eo+(2*(n+1)*((K:ℝ)+1))*Real.exp (-ℓ)+H*(deg/F+ph/Φ+cf/L)) := by
  classical
  let n : ℝ := Fintype.card V
  let K := Wh.K
  let T := initCanonical univ Wh.r hr
  let p := D/(n-1)
  let R : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let P := pathLaw (orderedLiftKernel G T W R) [] K
  let S := pathLaw (orderedTrueKernel G T W) [] K
  let H := ((K:ℝ)*(Wh.cap+1))*oneOrdinalScoreFactor m
  let deg := (∑ x,(degreeReal G x-D)^2)/n
  let ph := (∑ x,(φ x-1)^2)/n
  let cf := (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/n)^2)/n
  let Y := intervalThreshold ((Wh.cap:ℝ)+1) 1 (K:ℝ) ℓ
  let Tail := (Wh.r:ℝ)*Real.exp ((Wh.r:ℝ)*p*(Real.exp t-1)-t*Wh.cap)
  let Q := 1+2*Y+(M:ℝ)*δ+(K:ℝ)*Tail
  let J := 1+Y+(K:ℝ)*(δ+((K*(Wh.cap+1):ℕ):ℝ)*p+Tail)
  let Z := intervalThreshold ((Wh.cap:ℝ)*b) 1 (K:ℝ) ℓ
  let fD := fun x=>(degreeReal G x-D)^2
  let fP := fun x=>(φ x-1)^2
  let fA := fun y=>(coeff (fun x=>codegreeOff G x y) φ-D^2/n)^2
  let g := fun y=>finitePotential G ((Wh.r:ℝ)/n) (codegreeResidual G φ y) s
  let dBad := fun w=>F<liftedGoodHostScore fD W K Wh.cap d w
  let pBad := fun w=>Φ<liftedGoodHostScore fP W K Wh.cap d w
  let aBad := fun w=>L<liftedGoodHostScore fA W K Wh.cap d w
  let oBad := fun w=>ordinalCountScriptGood Wh.cap K [] ((countLabelEquiv K).symm w).1 ∧
    O<costSum (physicalOldLocalSquare G T W) (finalHistory K [] w)
  let wBad (w : Path (IntegerAction W×OrderedArrival W V) K) := ∃ i : Fin (K+1),
    let U := orderedFineCursor G T W (finalHistory i.val [] (takeTape K i.val (Nat.le_of_lt_succ i.isLt) w))
    Q<((active U.state.queue).length:ℝ) ∨ J<(U.state.roots.card:ℝ)
  let zBad (w : Path (IntegerAction W×OrderedArrival W V) K) := ∃ (y : V) (i : Fin (K+1)),
    Z≤|score (orderedGuardedPhysicalScore G T W (g y) R (literalLateLiftGuard G Wh T W d))
      (fun _=>true) i.val 0 [] (takeTape K i.val (Nat.le_of_lt_succ i.isLt) w)|
  let fail := fun w=>dBad w ∨ pBad w ∨ aBad w ∨ oBad w ∨ wBad w ∨ zBad w
  let exceed := fun w=>Etotal<(K:ℝ)*literalLateRowDeterministicBase n D Wh.r Wh.Δ Wh.cap t+
      (14*(2*(Wh.r:ℝ)/n)^2/a)*costSum (fun h=>literalLateRowSquareDebt G D (orderedFineCursor G T W h))
        (finalHistory K [] w)
  have hDom : probability P exceed≤probability P fail := by
    apply late_probability_supported_mono
    intro w hw hx
    by_contra hh
    have hd : liftedGoodHostScore fD W K Wh.cap d w≤F := le_of_not_gt (fun h=>hh (Or.inl h))
    have hph : liftedGoodHostScore fP W K Wh.cap d w≤Φ := le_of_not_gt (fun h=>hh (Or.inr (Or.inl h)))
    have hcf : liftedGoodHostScore fA W K Wh.cap d w≤L := le_of_not_gt (fun h=>hh (Or.inr (Or.inr (Or.inl h))))
    have ho : costSum (physicalOldLocalSquare G T W) (finalHistory K [] w)≤O := by
      apply le_of_not_gt
      intro h
      exact hh (Or.inr (Or.inr (Or.inr (Or.inl ⟨
        actual_late_supported_count_good G T W Wh.r Wh.cap p hp hp1 K w hw,h⟩))))
    have hw' : ∀ i : Fin (K+1),
        let U := orderedFineCursor G T W (finalHistory i.val [] (takeTape K i.val (Nat.le_of_lt_succ i.isLt) w))
        ((active U.state.queue).length:ℝ)≤Q ∧ (U.state.roots.card:ℝ)≤J := by
      intro i
      constructor
      · exact le_of_not_gt (fun h=>hh (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,Or.inl h⟩))))))
      · exact le_of_not_gt (fun h=>hh (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,Or.inr h⟩))))))
    have hz' (y : V) (i : Fin (K+1)) :
        |score (orderedGuardedPhysicalScore G T W (g y) R (literalLateLiftGuard G Wh T W d))
          (fun _=>true) i.val 0 [] (takeTape K i.val (Nat.le_of_lt_succ i.isLt) w)|≤Z :=
      le_of_lt (lt_of_not_ge (fun h=>hh (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y,i,h⟩)))))))
    have hDebt := actual_late_path_square_debt_cash_out G Wh W d hr hCW hC D t b e hN hD ht hb.le he
      hp hp1 φ s hPot hRem A hAlpha K le_rfl w hw F Φ L Q J Z O hd hph hcf ho hw' hz'
    change _<_ at hx
    have hM : 0≤(14*(2*(Wh.r:ℝ)/n)^2/a) := by positivity
    exact not_lt_of_ge ((add_le_add_right (mul_le_mul_of_nonneg_left hDebt hM) _).trans hCash) hx
  have hDp := actual_lifted_host_score_tail G Wh W d hr R K le_rfl hHalf hChild m hMix fD (fun _=>sq_nonneg _) F hF
  have hPp := actual_lifted_host_score_tail G Wh W d hr R K le_rfl hHalf hChild m hMix fP (fun _=>sq_nonneg _) Φ hΦ
  have hAp := actual_lifted_host_score_tail G Wh W d hr R K le_rfl hHalf hChild m hMix fA (fun _=>sq_nonneg _) L hL
  have hWp := actual_late_physical_width_roots_tail G Wh W d hr p hp hp1 K M hK le_rfl hCW
    δ t ℓ hδ ht hCrit hM hℓ hℓK
  have hZp := actual_literal_lift_all_signed_prefix_noise G Wh T W d hW p hp hp1 g b ℓ hb hC
    K hK hℓ hℓK hPot
  replace hDp : probability P dBad≤H*deg/F := by
    simpa only [H,deg,fD,mul_assoc] using hDp
  replace hPp : probability P pBad≤H*ph/Φ := by
    simpa only [H,ph,fP,mul_assoc] using hPp
  replace hAp : probability P aBad≤H*cf/L := by
    simpa only [H,cf,fA,mul_assoc] using hAp
  change eventMass P wBad≤_ at hWp
  change eventMass P zBad≤_ at hZp
  rw [←late_probability_eq_eventmass] at hWp hZp
  change probability P oBad≤Eo at hOld
  have hUnion : probability P fail≤probability P dBad+probability P pBad+probability P aBad+
      probability P oBad+probability P wBad+probability P zBad := by
    unfold fail
    linarith only [probability_union_le P dBad (fun x=>pBad x∨aBad x∨oBad x∨wBad x∨zBad x),
      probability_union_le P pBad (fun x=>aBad x∨oBad x∨wBad x∨zBad x),
      probability_union_le P aBad (fun x=>oBad x∨wBad x∨zBad x),
      probability_union_le P oBad (fun x=>wBad x∨zBad x),probability_union_le P wBad zBad]
  have hTail : probability P exceed≤Eo+(2*(n+1)*((K:ℝ)+1))*Real.exp (-ℓ)+H*(deg/F+ph/Φ+cf/L) := by
    have hF' := hDom.trans hUnion
    calc
      _≤H*deg/F+H*ph/Φ+H*cf/L+Eo+(2*((K:ℝ)+1))*Real.exp (-ℓ)+
          (2*n*((K:ℝ)+1))*Real.exp (-ℓ) := by
        exact hF'.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hDp hPp) hAp) hOld)
          hWp) hZp)
      _ = _ := by ring
  have hTV := actual_late_tv_from_physical_square_debt G Wh W d hr hW D a t hN hD hA ht
    hp hp1 hRD hDeg hFresh hQuota hHalf hQuarter K le_rfl Etotal hTotal
  change EventTVBound P.mass S.mass (probability P exceed+√Etotal) at hTV
  change EventTVBound P.mass S.mass
    (√Etotal+Eo+(2*(n+1)*((K:ℝ)+1))*Real.exp (-ℓ)+H*(deg/F+ph/Φ+cf/L))
  intro X
  exact (hTV X).trans ((add_le_add_left hTail _).trans_eq (by ring))

#print axioms terminal_late_joint_tail_to_tv
end
end JSP960.CriticalQuery.FixedSample
