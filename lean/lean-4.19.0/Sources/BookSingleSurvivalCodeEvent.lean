module

public import BookSingleSurvivalShortCodeHit
@[expose] public section

/-! # One finite code defines one event, not a union over factorizations -/
namespace JSP960.BookSingleSurvival.CodeEvent
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open Catalog Visits PriorCompetition SeedAndAncestors PathLayout LayoutDegrees
open ShapeCode HostFreeShape PreparedWitness WitnessTilt
open BlockAssembly ConcreteBlocks Replay FirstKeep FixedCodeMass JSP960.BookPrivateCavity
open scoped List ENNReal BigOperators
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

abbrev Code (n v₀ a b c : Nat) :=
  (Skeleton v₀ a b c × (Fin (a+b+c) → Fin n)) × Fin (a+b+c)

variable {n v₀ a b c : Nat}

def Code.roots (code : Code n v₀ a b c) : Fin 4 × Fin 4 := (code.1.1.1,code.1.1.2.1)

def Code.labels (code : Code n v₀ a b c) (i : Fin (a+b+c)) : Nat := (code.1.2 i).1

def Code.endpoints (code : Code n v₀ a b c) (seedLabels : Fin v₀ → Nat) : Nat × Nat :=
  (code.labels code.2, Fin.addCases seedLabels code.labels
    (Fin.cast (by omega : v₀+a+b+c = v₀+(a+b+c)) code.1.1.2.2.2))

def Code.Supports (code : Code n v₀ a b c) (roots : Fin 4 → Finset Edge)
    (seed : Finset Edge) (seedLabels : Fin v₀ → Nat) (E : Finset Edge) : Prop :=
  ∃ p l r : List Offer, PhysicalDecodes code.1.1 roots code.labels p l r ∧
    E = support seed ((p++l)++(p++r)) (code.endpoints seedLabels).1 (code.endpoints seedLabels).2

theorem Code.support_unique (code : Code n v₀ a b c) (roots : Fin 4 → Finset Edge)
    (seed : Finset Edge) (seedLabels : Fin v₀ → Nat) (E F : Finset Edge)
    (hE : code.Supports roots seed seedLabels E)
    (hF : code.Supports roots seed seedLabels F) : E = F := by
  obtain ⟨p,l,r,hP,rfl⟩ := hE
  obtain ⟨p',l',r',hQ,rfl⟩ := hF
  have hh := physical_decode_unique code.1.1 roots code.labels p l r p' l' r' hP hQ
  simp only [Prod.mk.injEq] at hh
  rw [hh.1,hh.2.1,hh.2.2]

def Code.Fits (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (X : Layout Root os L) : Prop :=
  X.r = root code.roots.1 ∧ X.s = root code.roots.2 ∧
    X.lenStem = a ∧ X.lenLeft = b ∧ X.lenRight = c ∧
    PhysicalDecodes code.1.1 (fun i => physicalFocus (focus (root i))) code.labels
      (X.stem.map Subtype.val) (X.left.map Subtype.val) (X.right.map Subtype.val)

theorem layout_eq_fields (X Y : Layout Root os L)
    (hr : X.r = Y.r) (hs : X.s = Y.s) (h1 : X.stem = Y.stem)
    (h2 : X.left = Y.left) (h3 : X.right = Y.right) : X = Y := by
  cases X
  cases Y
  simp_all

theorem code_layout_unique (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (X Y : Layout Root os L)
    (hX : code.Fits root focus X) (hY : code.Fits root focus Y) :
    X = Y := by
  obtain ⟨hx,hy,_,_,_,he⟩ := hX
  obtain ⟨hz,hw,_,_,_,hh⟩ := hY
  have hEq := physical_decode_unique code.1.1 _ code.labels _ _ _ _ _ _ he hh
  simp only [Prod.mk.injEq] at hEq
  have hMap : Function.Injective (List.map ((↑) : OfferType os → Offer)) :=
    List.map_injective_iff.mpr Subtype.val_injective
  exact layout_eq_fields X Y (hx.trans hz.symm) (hy.trans hw.symm)
    (hMap hEq.1) (hMap hEq.2.1) (hMap hEq.2.2)

section Events

variable [Fintype Root] [DecidableEq Root]
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

def CanRealize (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (fuel d : Nat) (t : ℝ) : Prop :=
  (X.stem++X.left).length < d ∧ (X.stem++X.right).length < d ∧
  ∃ get : Address Root g os L → ℝ,
    pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) ∧
    pathConditions get fuel (rootCall X.s (focus X.s)) t (X.stem++X.right)

def event (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g))
    (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ) :
    Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) := by
  classical
  exact if h : ∃ X : Layout Root os L, code.Fits root focus X ∧ CanRealize X focus fuel d t
    then (Shape.conditioningWitness (prepared (Classical.choose h) focus fuel hCap)).event else ∅

theorem event_eq (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ)
    (X : Layout Root os L) (hFit : code.Fits root focus X) (hX : CanRealize X focus fuel d t) :
    event code root focus fuel d hCap t =
      (Shape.conditioningWitness (prepared X focus fuel hCap)).event := by
  classical
  have hh : ∃ X : Layout Root os L, code.Fits root focus X ∧ CanRealize X focus fuel d t :=
    ⟨X,hFit,hX⟩
  unfold event
  rw [dite_eq_left hh,code_layout_unique code root focus _ X (Classical.choose_spec hh).1 hFit]

theorem event_of_actual_paths
    (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ)
    (X : Layout Root os L) (hFit : code.Fits root focus X)
    (hShort : (X.stem++X.left).length < d ∧ (X.stem++X.right).length < d)
    (x : ∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i)
    (hL : pathConditions (flatten firstBlock x) fuel (rootCall X.r (focus X.r)) t (X.stem++X.left))
    (hR : pathConditions (flatten firstBlock x) fuel (rootCall X.s (focus X.s)) t (X.stem++X.right))
    (hUnit : ∀ o : Address Root g os L, flatten firstBlock x o ∈ Icc (0:ℝ) 1) :
    x ∈ event code root focus fuel d hCap t := by
  rw [event_eq code root focus fuel d hCap t X hFit ⟨hShort.1,hShort.2,_,hL,hR⟩,
    Shape.witness_eq]
  exact paths_imply_prepared_needs X focus fuel hCap _ t t hL hR (fun _ => hUnit _)

theorem event_measurable
    (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (fuel d : Nat) (hCap : fuel ≤ L+1) (t : ℝ) :
    MeasurableSet (event (os:=os) code root focus fuel d hCap t) := by
  classical
  unfold event
  split
  · rw [Shape.witness_eq]
    exact (Shape.needs_measurable _).preimage
      (flatten_preserves clockMeasure (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L))).measurable
  · exact MeasurableSet.empty

theorem chosen_code_mass
    (code : Code n v₀ a b c) (root : Fin 4 → Root)
    (focus : Root → Finset (HostEdge g)) (tags : List Root)
    (fuel d : Nat) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (hw : ∀ T ∈ os, Eligible g T)
    (hReg : ∀ i, Regular (physicalCall (rootCall (L:=L) (os:=os) (root i) (focus (root i)))))
    (hCal : ∀ X : Layout Root os L, code.Fits root focus X →
      CanRealize X focus fuel d t → PreparedCalibration.SiteCalibrated X focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    (ContinuousConditioning.afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff) (event code root focus fuel d hCap t)).toReal ≤
      ((OffPathEnvelope.scale D)^3 * (2*WitnessMass.timeBudget D)^(a+b+c)) /
        ((3:ℝ)/4)^2 / ((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ)) := by
  classical
  by_cases h : ∃ X : Layout Root os L, code.Fits root focus X ∧ CanRealize X focus fuel d t
  · obtain ⟨X,hFit,hReal⟩ := h
    have hReal' := hReal
    obtain ⟨_,_,get,hL,hR⟩ := hReal'
    have hLegal (i : Ind X) : X.clock focus i ∈ Catalog.catalog (X.clock focus i).1 := by
      have hr := hFit.1.symm ▸ hReg code.roots.1
      have hs := hFit.2.1.symm ▸ hReg code.roots.2
      exact (SiteReady.layout_slots hw X focus hr hs hL hR i).1
    rw [event_eq code root focus fuel d hCap t X hFit hReal]
    have hh := positive_prepared_code_mass_real X focus tags fuel hCap cutoff hD hLegal
      (hCal X hFit hReal) hKeep
    refine hh.trans_eq ?_
    rw [hFit.2.2.1,hFit.2.2.2.1,hFit.2.2.2.2.1]
  · unfold event
    rw [dite_eq_right h]
    simp only [measure_empty,ENNReal.toReal_zero]
    have hscale := OffPathEnvelope.scale_pos hD.le
    have hbudget := AnnealedBudget.timeBudget_nonneg hD
    positivity

end Events

end
end JSP960.BookSingleSurvival.CodeEvent

