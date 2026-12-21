module

public import SATEnergyOwnerPerspective
public import SATEnergyRedrawSites
public import SATEnergyRedrawBlocks
public import SATEnergyRedrawLocal
@[expose] public section

/-! Under independent redraws, the weak prediction is local to the
owner of the vacancy. Other word likelihoods integrate to one, not
merely to a dimension-dependent bound. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
open Response.SATGraph.Bipartite.Stage
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

variable {Y : Type} [Fintype Y] (s : Frame Y)

abbrev Place := Σ o : s.Site, Fin (s.n o)
abbrev ReportsAt (o : s.Site) := Fin (s.n o) → SimplexRow s.colours

def cavityWeight (a : s.Place) (o : s.Site) (q : s.ReportsAt o) (u : s.Fresh) :=
  ∏ k, if s.addr ⟨o,k⟩ = s.addr a then (1 : ℝ)
    else (q k).val (s.letter o k u) / (newSample s).garden.p.w (s.letter o k u)

def cavityProject (a : s.Place) (f : UnitTest s.colours) (o : s.Site) (q : s.ReportsAt o) :=
  f.project (Probe.uniform s.Fresh) (s.letter a.1 a.2) (s.cavityWeight a o q)

def fullMass (o : s.Site) :=
  localZ (newSample s).garden.p (Probe.uniform s.Fresh) (s.letter o)

theorem cofactor_split (a : s.Place) (x : ∀ o, s.ReportsAt o) (z : s.Tape) :
    excludeWeight (newSample s).garden (s.addr a) (flattenBlocks s.addr x) z =
      ∏ o, s.cavityWeight a o (x o) (z o) := by
  let h := fun j : Slate.At (s.u*3) => if j = s.addr a then (1 : ℝ) else
    (flattenBlocks s.addr x j).val (s.observed z j) / (newSample s).garden.p.w (s.observed z j)
  change (∏ j, h j) = _
  rw [← Equiv.prod_comp s.addr h, Fintype.prod_sigma]
  simp only [h,letter_eq,flatten_apply,cavityWeight]

theorem not_open (a : s.Place) (o : s.Site) (ho : a.1 ≠ o) (x : s.ReportsAt o) :
    avg (Probe.uniform s.Fresh) (s.cavityWeight a o x) = s.fullMass o x := by
  have he (k : Fin (s.n o)) : s.addr ⟨o,k⟩ ≠ s.addr a :=
    fun e => ho (congrArg Sigma.fst (s.addr.injective e)).symm
  apply congrArg (avg _)
  funext u
  simp only [cavityWeight,ite_eq_right (he _)]

theorem payout_split (a : s.Place) (f : UnitTest s.colours) (x : ∀ o, s.ReportsAt o) :
    fullPayout (newSample s).garden (s.addr a) f (flattenBlocks s.addr x) =
      ∏ o, if a.1=o then s.cavityProject a f o (x o) else s.fullMass o (x o) := by
  have hg : (fun z : s.Tape => portColour (newSample s).garden z (s.addr a)) =
      fun z => s.letter a.1 a.2 (z a.1) := by
    funext z
    exact s.letter_eq z _ _
  rw [fullPayout,show excludeWeight (newSample s).garden (s.addr a)
    (flattenBlocks s.addr x) = _ from funext (s.cofactor_split a x)]
  change f.project (iid (Probe.uniform s.Fresh) s.Site)
    (fun z : s.Tape => portColour (newSample s).garden z (s.addr a))
      (fun z => ∏ o, s.cavityWeight a o (x o) (z o)) = _
  rw [hg]
  refine (project_iid (Probe.uniform s.Fresh) (fun o => s.cavityWeight a o (x o)) a.1 (s.letter a.1 a.2) f).trans ?_
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ a.1), ite_eq_left rfl]
  apply congrArg (s.cavityProject a f a.1 (x a.1) * ·)
  refine prod_congr (by ext; simp) fun j hj => ?_
  have hn := Ne.symm (mem_erase.mp hj).1
  rw [ite_eq_right hn,s.not_open _ _ hn]

def localUpdate (v : ReportLaw s.colours) (f : UnitTest s.colours) (a : s.Place) :=
  ∫ q, s.cavityProject a f a.1 q
    ∂Measure.pi (fun _ => (v (!(s.side a.1)) : Measure (SimplexRow s.colours)))

omit [Fintype Y] in
theorem ownerLaw (v : ReportLaw s.colours) (o : s.Site) :
    blockLaw s.addr (allReports v) o =
      Measure.pi (fun _ : Fin (s.n o) => (v (!(s.side o)) : Measure (SimplexRow s.colours))) := by
  unfold blockLaw
  simp only [allReports,addr_side]

theorem weak_one_local (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v) (f : UnitTest s.colours)
    (a : s.Place) (d : Slate.Garden.Color (newSample s).garden) :
    (addPacket ((newSample s).garden.requests (s.addr a)) d).weakPrediction (newSample s).garden.p
      ((newSample s).garden.order (s.addr a)) (Slate.Garden.answerAt (s.addr a) d) f v =
        s.localUpdate v f a := by
  rw [weak_as_full,flatten_integral s.addr (allReports v)
    (fullPayout_meas _ _ d f)]
  have hn (o : s.Site) :
      (∫ q, s.fullMass o q ∂blockLaw s.addr (allReports v) o) = 1 := by
    rw [ownerLaw]
    exact localZ_one _ _ _ v hb (newSample s).garden.hp (fun _ => !(s.side o))
  simp_rw [s.payout_split]
  refine Eq.trans ?_ ((single_owner_read (blockLaw s.addr (allReports v)) s.fullMass hn a.1
      (s.cavityProject a f)).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact prod_congr rfl (fun j _ => by by_cases hj : a.1 = j <;> simp only [hj,ite_true,ite_false])
  · rw [ownerLaw]
    rfl

theorem weakUpdate_eq_local (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v) (c : Bool) (f : UnitTest s.colours) :
    (newSample s).garden.weakUpdate c f v =
      avg (Probe.uniform (Fin (s.u*3))) (fun j => s.localUpdate v f (s.addr.symm (j,c))) := by
  unfold Slate.Garden.weakUpdate
  apply congrArg (avg _)
  funext j
  have he (i : Slate.At (s.u*3)) (d : Slate.Garden.Color (newSample s).garden) :
      (addPacket ((newSample s).garden.requests i) d).weakPrediction (newSample s).garden.p
        ((newSample s).garden.order i) (Slate.Garden.answerAt i d) f v =
      s.localUpdate v f (s.addr.symm i) := by
    obtain ⟨a,rfl⟩ := s.addr.surjective i
    rw [Equiv.symm_apply_apply]
    exact s.weak_one_local v hb f a d
  simp only [he,avg_const]

#print axioms weakUpdate_eq_local
end Response.SATModel.EnergyBridge.WindowTrace.Frame
