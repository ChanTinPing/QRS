module

public import TerminalDegreePhysicalGrid
public import TerminalDegreeTailPower
@[expose] public section

/-! Actual mixed scout experiment gives a uniform relative degree
bound on the physical-only grid. Projecting out dummy bits is exact. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

def degreePhysicalSeedLaw (g : Graph) (N : ℕ) (u : Fin N)
    (hu : (degreeSite (degreePhysicalGraph N g) u).Nonempty) : FiniteLaw (Fin N) :=
  uniformRootLaw (degreeSite (degreePhysicalGraph N g) u) hu

theorem degree_native_grid_probability {R m fuel J M : ℕ} {q δ : ℝ}
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (hu : ∀ u : Fin N,(degreeSite (degreePhysicalGraph N g) u).Nonempty)
    (hc : ∀ u v : Fin N,(degreePhysicalGraph N g).Adj u v→
      Regular (physicalCall (degreeGridCall g os L u v)) ∧ fuel+(degreeGridCall g os L u v).history.back.length≤L+1)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hRate : ∀ (u : Fin N) (a : List (Fin N×DegreeDriverRecord g os L R m)),
      let k := join (degreePhysicalSeedLaw g N u (hu u))
        (degreeDriverPrivate ((degreePhysicalGraph N g).Adj u) (degreeGridCall g os L u) fuel J M a)
      (1-δ)*q≤probability k (fun z=>degreeLowerCertificate z.2.2=true) ∧
      probability k (fun z=>degreeUpperCertificate z.2.2=true)≤(1+δ)*q) :
    probability (gridLaw (E:=OfferType os) m)
      (fun z=>degreeRatioBad (degreePhysicalGraph N g) (degreePhysicalProxy N g os L m fuel z) q δ)≤
      (N:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16) := by
  classical
  let P := gridLaw (E:=DegreeDriverKey g os L R) m
  let P₀ := gridLaw (E:=OfferType os) m
  let T₀ := degreePhysicalProxy N g os L m fuel
  let proj (x : DegreeDriverKey g os L R→Fin (m+1)) (t : OfferType os) := x (Sum.inl t)
  let T (y : DegreeDriverKey g os L R→Fin (m+1)) := degreePhysicalProxy N g os L m fuel (proj y)
  let dec (y : DegreeDriverKey g os L R→Fin (m+1)) : DecidableRel (T y).Adj := by
    unfold T
    infer_instance
  let F (u : Fin N) := terminalSeedWitnessLaw P (degreePhysicalSeedLaw g N u (hu u)) R
  let k (u : Fin N) (h : List (Fin N×DegreeDriverRecord g os L R m)) :=
    join (degreePhysicalSeedLaw g N u (hu u))
      (degreeDriverPrivate ((degreePhysicalGraph N g).Adj u) (degreeGridCall g os L u) fuel J M h)
  let aud (u : Fin N) (a : (DegreeDriverKey g os L R→Fin (m+1))×Path (Fin N) R) :=
    degreePathAudit (degreeDriverRun ((degreePhysicalGraph N g).Adj u) (degreeGridCall g os L u) fuel J)
        a.1 R [] a.2
  let Lb (_ : Fin N) (_ : List (Fin N×DegreeDriverRecord g os L R m))
      (v : Fin N×DegreeDriverRecord g os L R m) := degreeLowerCertificate v.2.2
  let Ub (_ : Fin N) (_ : List (Fin N×DegreeDriverRecord g os L R m))
      (v : Fin N×DegreeDriverRecord g os L R m) := degreeUpperCertificate v.2.2
  have hI (u : Fin N) : mapLaw (F u) id = F u := by
    apply eqLaw_of_mass
    funext x
    rw [←reference_event_atom,reference_event_mapLaw]
    exact reference_event_atom (F u) x
  have hB := terminal_uniform_degree_mesh_from_trials
    (degreePhysicalGraph N g) m R q δ hq hδ hδ3 T hu
    (fun _ _=>degree_physical_proxy_below _ _ _ _ _ _ _) F k Lb Ub
    (fun _=>id) aud hI
    (fun u=>degree_driver_native_path_law hw ((degreePhysicalGraph N g).Adj u)
      (degreeGridCall g os L u) fuel J M (hc u) hM (degreePhysicalSeedLaw g N u (hu u)))
    (fun u a=>(hRate u a).1) (fun u a=>(hRate u a).2)
    (fun u z _=>by
      obtain ⟨x,s⟩ := z
      simpa only [Lb, Ub, aud, id, T, proj, terminalTruthTrialCount] using
        degree_physical_grid_path_bracket g os L m R fuel J u x s)
  rw [Fintype.card_fin] at hB
  have hm : mapLaw P proj=P₀ :=
    degree_finite_iid_reindex Sum.inl Sum.inl_injective (fun _=>uniformFinite (Fin (m+1)))
  have hE := reference_event_mapLaw P proj
    (fun z=>degreeRatioBad (degreePhysicalGraph N g) (T₀ z) q δ)
  rw [hm] at hE
  have hProb (p : FiniteLaw ((OfferType os)→Fin (m+1))) (A : ((OfferType os)→Fin (m+1))→Prop) :
      eventProb p A=probability p A := by
    unfold eventProb probability
    rfl
  have hProb' (p : FiniteLaw ((DegreeDriverKey g os L R)→Fin (m+1)))
      (A : ((DegreeDriverKey g os L R)→Fin (m+1))→Prop) :
      eventProb p A=probability p A := by
    unfold eventProb probability
    rfl
  rw [hProb,hProb'] at hE
  change probability P₀ (fun z=>degreeRatioBad (degreePhysicalGraph N g) (T₀ z) q δ)≤_
  change probability P ((fun z => degreeRatioBad (degreePhysicalGraph N g) (T₀ z) q δ) ∘ proj) ≤ _ at hB
  exact hE.trans_le hB

theorem degree_native_rank_probability {R fuel : ℕ} {q δ : ℝ}
    (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup) (hf : Fintype.card (OfferType os)≤fuel)
    (m₀ : ℕ)
    (hm : ∀ m≥m₀, probability (gridLaw (E:=OfferType os) m)
      (fun z=>degreeRatioBad (degreePhysicalGraph N g) (degreePhysicalProxy N g os L m fuel z) q δ)≤
      (N:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16)) :
    probability (uniformFinite (GridRank (OfferType os)))
      (fun e=>degreeRatioBad (degreePhysicalGraph N g)
        (degreePhysicalGraph N (scan g (List.ofFn (fun i=>(e i).1))).1) q δ)≤
      (N:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16) := by
  apply degree_uniform_mesh_error_elimination _ ((Fintype.card (OfferType os):ℝ)^2) _ m₀
  intro m hm₀
  have h := terminal_uniform_degree_rank_gate_from_mesh
    (degreePhysicalGraph N g) m R q δ (degreePhysicalProxy N g os L m fuel)
    (fun e=>degreePhysicalGraph N (scan g (List.ofFn (fun i=>(e i).1))).1)
    (fun x e h=>degree_physical_proxy_chamber hi hg hf e x h)
    (by simpa only [Fintype.card_fin] using hm m hm₀)
  simpa only [Fintype.card_fin] using h

#print axioms degree_native_grid_probability
#print axioms degree_native_rank_probability
end
end JSP960.TerminalDegreeAdaptive
