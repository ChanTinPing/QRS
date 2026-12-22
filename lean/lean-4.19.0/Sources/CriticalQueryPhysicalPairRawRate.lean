module

public import CriticalQueryPhysicalPairFixedCounts
@[expose] public section

/-! This is the physical fixed-count raw surplus probability estimate.
The rate uses the actual mean degree; the p_G term is D/(n-1), not the
Perron location or an externally chosen nominal density. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def terminalRelativeDegreeVariance (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let D := forestActualMeanDegree (univ : Finset V) G
  forestUniformMean (univ : Finset V) (fun x=>(1-degreeReal G x/D)^2)

omit [DecidableEq V] in
theorem actual_uniform_raw_codegree_rate (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : 1<(Fintype.card V:ℝ)) (hD : 0<forestActualMeanDegree (univ : Finset V) G) :
    let N := (Fintype.card V:ℝ)
    let D := forestActualMeanDegree (univ : Finset V) G
    let v := terminalRelativeDegreeVariance G
    |(D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N)/D-D/(N-1)|
      ≤D*v/N+1/N+D/(N*(N-1)) := by
  let N := (Fintype.card V:ℝ)
  let D := forestActualMeanDegree (univ : Finset V) G
  let v := terminalRelativeDegreeVariance G
  change 0 < D at hD
  have hn : 0<N := (by norm_num : (0:ℝ)<1).trans hN
  have hN' : 0<N-1 := sub_pos.mpr hN
  have hv : 0≤v := by unfold v terminalRelativeDegreeVariance forestUniformMean; positivity
  have E : ∑ x,(degreeReal G x-D)^2=N*D^2*v := by
    have e (x : V) : (degreeReal G x-D)^2=D^2*(1-degreeReal G x/D)^2 := by
      field_simp [hD.ne']; ring
    simp_rw [e,←mul_sum]
    change D^2*(∑ x,(1-degreeReal G x/D)^2)=_
    unfold v terminalRelativeDegreeVariance forestUniformMean
    rw [card_univ]
    change _=N*D^2*((∑ x,(1-degreeReal G x/D)^2)/N)
    field_simp
  change |(D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N)/D-D/(N-1)|≤_
  rw [E,show (D^2/N+N*D^2*v/N^2-D/N)/D-D/(N-1)=
    (D*v/N-1/N)-D/(N*(N-1)) by field_simp [hD.ne',hn.ne',hN'.ne']; ring]
  have h1 : 0≤D*v/N := by positivity
  have h2 : 0≤1/N := by positivity
  have h3 : 0≤D/(N*(N-1)) := by positivity
  have H1 : |D*v/N-1/N|≤D*v/N+1/N := by
    simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg h1,abs_of_nonneg h2] using
      abs_add_le (D*v/N) (-(1/N))
  have H2 : |(D*v/N-1/N)-D/(N*(N-1))|≤|D*v/N-1/N|+D/(N*(N-1)) := by
    simpa only [←sub_eq_add_neg,abs_neg,abs_of_nonneg h3] using
      abs_add_le (D*v/N-1/N) (-(D/(N*(N-1))))
  exact H2.trans (add_le_add_left H1 _)

theorem protected_physical_raw_rate_from_fixed_counts
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hNear : ∀ x,(neighbors G x).Nonempty)
    (hN : 1<(Fintype.card V:ℝ)) (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hmin : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x)
    (hmax : ∀ x,degreeReal G x≤2*forestActualMeanDegree (univ : Finset V) G)
    (δ : ℝ) (hδ : 0≤δ) (hOp : forestSpectralOpOK (univ : Finset V) G δ)
    (codeCap room loss ε : ℝ) (hCap : 0≤codeCap)
    (hcode : ∀ x y,codegreeOff G x y≤codeCap) (hR : 0<room) (hLoss : 0≤loss) (hε : 0≤ε)
    (A : PairArms V) (j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ)) (d : V)
    (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V))
    (he : let C := protectedPairHistory G T W A j d room loss h
          let D := forestActualMeanDegree (univ : Finset V) G
          let N := (Fintype.card V:ℝ)
          let ω := Real.sqrt (12*(Real.sqrt δ/D)^2+18*terminalRelativeDegreeVariance G)
          ω^C.leftSteps*(2*N)≤ε ∧ ω^C.rightSteps*(2*N)≤ε) :
    let C := protectedPairHistory G T W A j d room loss
    let Q := orderedFixedReferenceCounts G T W n h a
    let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
    let N := (Fintype.card V:ℝ)
    let D := forestActualMeanDegree (univ : Finset V) G
    let v := terminalRelativeDegreeVariance G
    |pathMean Q (fun z=>codegreeOff G (F z).left (F z).right/D)-D/(N-1)|≤
      (2*codeCap/D)*((loss/room)*((C h).remaining:ℝ)+probability Q (fun z=>(F z).remaining≠0))+
      (8*(2*ε+ε^2)+12*Real.sqrt v+v)*D/N+1/N+D/(N*(N-1)) := by
  dsimp only
  let C := protectedPairHistory G T W A j d room loss
  let Q := orderedFixedReferenceCounts G T W n h a
  let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
  let N := (Fintype.card V:ℝ)
  let D := forestActualMeanDegree (univ : Finset V) G
  let v := terminalRelativeDegreeVariance G
  let P := ordinaryNeighborLaw G hNear
  let f := codegreeOff G
  let M := D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N
  have hp := protected_pair_fixed_count_endpoints G T W hNear f codeCap hCap
    (fun x y=>by rw [abs_of_nonneg (off_codegree_nonneg G x y)]; exact hcode x y)
    A j d room loss hR hLoss n a h
  have hm := actual_host_mixed_endpoint_codegree G hNear δ hδ hD hmin hmax hOp
    (C h).leftSteps (C h).rightSteps (C h).left (C h).right ε hε he
  change |pairBackwardValue P f (C h)-M|≤ (8*(2*ε+ε^2)+12*Real.sqrt v)*D^2/N at hm
  have ht := (abs_sub_le (pathMean Q (fun z=>f (F z).left (F z).right))
    (pairBackwardValue P f (C h)) M).trans (add_le_add hp hm)
  have hT := div_le_div_of_nonneg_right ht hD.le
  have habs : |(pathMean Q (fun z=>f (F z).left (F z).right))-M|/D=
      |(pathMean Q (fun z=>f (F z).left (F z).right))/D-M/D| := by
    rw [←sub_div,abs_div,abs_of_nonneg (show 0≤D from hD.le)]
  rw [habs] at hT
  have heval : (pathMean Q fun z=>f (F z).left (F z).right)/D =
    pathMean Q (fun z=>f (F z).left (F z).right/D) := by
    simp only [pathMean,sum_div,mul_div_assoc]
  rw [heval] at hT
  refine (abs_sub_le (pathMean Q (fun z=>f (F z).left (F z).right/D)) (M/D) (D/(N-1))).trans ?_
  apply (add_le_add hT (actual_uniform_raw_codegree_rate G hN hD)).trans_eq
  change ((2*codeCap*(loss/room)*((C h).remaining:ℝ)+2*codeCap*probability Q (fun z=>(F z).remaining≠0))+
      (8*(2*ε+ε^2)+12*Real.sqrt v)*D^2/N)/D+(D*v/N+1/N+D/(N*(N-1)))=_
  dsimp only [D,N,v]
  field_simp [hD.ne']
  ring

#print axioms protected_physical_raw_rate_from_fixed_counts
end
end JSP960.CriticalQuery.FixedSample
