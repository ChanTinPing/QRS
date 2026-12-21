module

public import CriticalQueryPhysicalIidOffspring
public import CriticalQueryReverseCountLiftTV
public import CriticalQueryTrueCommonOracleStep
@[expose] public section

/-! Use the genuine fixed-size scheduler's kernel in the reverse count lift.
A restart and an inactive step both emit none; their different actual latent
updates remain in the tape. At exceptional (including impossible) fine
histories the universal squared-Hellinger allowance is 2, not an approximation. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev IntegerAction (W : ℕ) := Option (Fin (W+3))

def integerArrival (W : ℕ) : Arrival (V:=V)→IntegerAction W
  | some (.inl S) => some (offspringCountWindow W S)
  | _ => none

def canonicalIntegerKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) :
    List (IntegerAction W×Arrival (V:=V))→FiniteLaw (IntegerAction W×Arrival (V:=V)) :=
  fun h => mapLaw (arrivalLaw G (canonicalSchedule G T (h.map Prod.snd)))
           (fun z=>(integerArrival W z,z))

def referenceIntegerKernel {W : ℕ} (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (remaining : List (IntegerAction W)→Option ℕ) :
    List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
  fun h=>match remaining h with
    | none => mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
    | some R => mapLaw (iidPhysicalOffspring p hp hp1 R W) some

def physicalCountAllowance (m k N R : ℕ) (p a : ℝ) : ℝ :=
  let q := (k:ℝ)/N
  16*((m:ℝ)/((N:ℝ)-m))+8*m*q^2+2*R*p^2+((m:ℝ)*q-(R:ℝ)*p)^2/a

def physicalCountRegular (m k N R W : ℕ) (p a : ℝ) : Prop :=
  m<N ∧ 0<k ∧ k<N ∧ m≤W+2 ∧
    a≤(m:ℝ)*((k:ℝ)/N) ∧ a≤(R:ℝ)*p

def pairIntegerAllowance (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (p a : ℝ) (ref : Option ℕ) (act : ArrivalAction V) : ℝ := by
  classical
  exact match ref,act with
    | some R,.pop x U k _ =>
      let m := (hostHits G x U).card
      if physicalCountRegular m k U.card R W p a then physicalCountAllowance m k U.card R p a
      else 2
    | none,.pop .. => 2
    | some _,_ => 2
    | none,_ => 0

theorem hsq_le_two_any {X : Type*} [Fintype X] (P Q : FiniteLaw X) : hsq P Q≤2 := by
  rw [hsq_aff]
  have ha : 0≤aff P Q := sum_nonneg (fun i _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

theorem integer_pop_emission_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card) :
    mapLaw (arrivalLaw G (.pop x U k hk)) (integerArrival W)=
      mapLaw (mapLaw (trueReadSubset U k hk (hostHits G x U)) (offspringCountWindow W)) some := by
  rw [arrivalLaw,map_comp_law,map_comp_law]
  rfl

theorem integer_row_hsq_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (p a : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (ref : Option ℕ) (act : ArrivalAction V) :
    hsq (mapLaw (arrivalLaw G act) (integerArrival W))
      (match ref with
        | none => mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
        | some R => mapLaw (iidPhysicalOffspring p hp.le hp1.le R W) some)≤
      pairIntegerAllowance G W p a ref act := by
  classical
  cases ref with
  | none =>
    cases act with
    | pop => exact hsq_le_two_any _ _
    | root U hU =>
      rw [arrivalLaw,map_comp_law]
      change hsq (mapLaw (uniformRootLaw U hU) (fun _=>none)) _ ≤ (0:ℝ)
      rw [mapLaw_constant]
      simp [hsq]
    | inactive =>
      have hE : mapLaw (arrivalPointLaw (none : Arrival (V:=V))) (integerArrival W)=
          mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none) := by
        apply eqLaw_of_mass
        funext y
        cases y <;> simp [mapLaw,pushMass,arrivalPointLaw,nilLaw,integerArrival]
      rw [arrivalLaw,hE]
      simp [hsq,pairIntegerAllowance]
  | some R =>
    cases act with
    | root | inactive => exact hsq_le_two_any _ _
    | pop x U k hk =>
      rw [integer_pop_emission_exact]
      unfold pairIntegerAllowance
      dsimp only
      split
      next hgood =>
        obtain ⟨hm,hk0,hk1,hW,ha1,ha2⟩ := hgood
        cases k with
        | zero => simp at hk0
        | succ k =>
          let B := hostHits G x U
          have hBU : ∀ y∈B.toList,y∈U := by
            intro y hy
            exact (filter_subset _ _ : B⊆U) (mem_toList.mp hy)
          have hl : B.toList.length=B.card := by simp
          have he : ((k:ℝ)+1)/U.card=((k.succ:ℕ):ℝ)/U.card := by push_cast; rfl
          refine (hsq_mapLaw _ _ some).trans ?_
          have HH := physical_integer_count_vs_iid_offspring_hsq U k B.toList
            B.nodup_toList hBU (hl.symm ▸ hm) hk1 R W (hl.symm ▸ hW) p a hp hp1 ha
            (by simpa only [hl,he] using ha1) ha2
          simpa only [toList_toFinset,hl,he,physicalCountAllowance] using HH
      next => exact hsq_le_two_any _ _

theorem true_canonical_integer_lift_path_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W n : ℕ)
    (p a : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (remaining : List (IntegerAction W)→Option ℕ) (e : ℝ) (he : 0≤e) :
    let K := canonicalIntegerKernel G T W
    let L := referenceIntegerKernel p hp.le hp1.le remaining
    let B := fun h : List (IntegerAction W×Arrival (V:=V)) =>
      pairIntegerAllowance G W p a (remaining (h.map Prod.fst))
        (canonicalSchedule G T (h.map Prod.snd))
    EventTVBound (pathLaw (liftPath K L none) [] n).mass (pathLaw K [] n).mass
      (probability (pathLaw (liftPath K L none) [] n)
        (fun w=>e<costSum B (finalHistory n [] w))+√e) := by
  dsimp only
  apply reverse_count_lift_full_fine_tv_from_bound _ _ _ _ _ he
  intro w
  unfold canonicalIntegerKernel
  rw [map_comp_law]
  exact integer_row_hsq_bound G W p a hp hp1 ha _ _

#print axioms true_canonical_integer_lift_path_tv
end
end JSP960.CriticalQuery.FixedSample

