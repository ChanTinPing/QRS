module

public import TrueFourCycleEffectiveDissipation
@[expose] public section

/-! Exact alternating Boolean expansion of a finite, parent-omitted
effective path query. The left and right expansions use the same
physical path and its outside lifetimes. Reflection changes which
endpoint of a factor is the next spoke; merely reversing the same
next-spoke list would be incorrect. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

structure EffectivePathStep where
  mark : ℝ
  nextDeath : ℝ
  sideDeath : ℝ

def EffectivePathStep.eligible (s : EffectivePathStep) (cut : ℝ) : Bool :=
  decide (s.mark < cut ∧ s.mark < s.nextDeath ∧ s.mark < s.sideDeath)

def pathBoolWeight (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem pathBoolWeight_and (a b : Bool) :
    pathBoolWeight (a && b) = pathBoolWeight a * pathBoolWeight b := by
  cases a <;> cases b <;> simp [pathBoolWeight]

@[simp] theorem pathBoolWeight_not (a : Bool) :
    pathBoolWeight (!a) = 1-pathBoolWeight a := by cases a <;> norm_num [pathBoolWeight]

/-- The queried spoke at the current outer horizon has already passed
its own outside-lifetime check. A child check uses the child's mark,
not the former endpoint horizon. -/
def normalizedEffectivePath : List EffectivePathStep → ℝ → Bool
  | [], _ => true
  | s::ls, cut => !(s.eligible cut && normalizedEffectivePath ls s.mark)

def effectivePathEndpoint (D : ℝ) (ls : List EffectivePathStep) (cut : ℝ) : Bool :=
  decide (cut < D) && normalizedEffectivePath ls cut

def weightedPathProbeEntries : List EffectivePathStep → ℝ → List ℝ
  | [], _ => [1]
  | s::ls, cut =>
    1::((weightedPathProbeEntries ls s.mark).map (fun a => pathBoolWeight (s.eligible cut)*a))

def alternatingPathSum : List ℝ → ℝ
  | [] => 0
  | x::ls => x-alternatingPathSum ls

theorem alternatingPathSum_map_mul (L : List ℝ) (c : ℝ) :
    alternatingPathSum (L.map (fun x => c*x)) = c*alternatingPathSum L := by
  induction L with
  | nil => simp [alternatingPathSum]
  | cons x ls ih => simp only [List.map_cons,alternatingPathSum,ih]; ring

theorem normalizedEffectivePath_eq_alternating (ls : List EffectivePathStep) (cut : ℝ) :
    pathBoolWeight (normalizedEffectivePath ls cut) =
      alternatingPathSum (weightedPathProbeEntries ls cut) := by
  induction ls generalizing cut with
  | nil => norm_num [normalizedEffectivePath,pathBoolWeight,weightedPathProbeEntries,alternatingPathSum]
  | cons s ls ih =>
    simp only [normalizedEffectivePath,pathBoolWeight_not,pathBoolWeight_and,weightedPathProbeEntries,
      alternatingPathSum,alternatingPathSum_map_mul,ih]

theorem weightedPathProbeEntries_length (ls : List EffectivePathStep) (cut : ℝ) :
    (weightedPathProbeEntries ls cut).length = ls.length+1 := by
  induction ls generalizing cut with
  | nil => rfl
  | cons s ls ih =>
    simp only [weightedPathProbeEntries,List.length_cons,List.length_map,ih]

theorem alternatingPathSum_eq_finSum (ws : List ℝ) :
    alternatingPathSum ws = ∑ k : Fin ws.length, (-1:ℝ)^k.val*ws.get k := by
  induction ws with
  | nil => simp [alternatingPathSum]
  | cons a ws ih =>
    rw [alternatingPathSum,ih]
    change _ = ∑ k : Fin (ws.length+1), (-1:ℝ)^k.val*(a::ws).get k
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero,List.get_cons_succ,Fin.val_zero,pow_zero,one_mul,
      Fin.val_succ,pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl

def fullEffectivePathPrefixes (D : ℝ) (ls : List EffectivePathStep) (cut : ℝ) : List ℝ :=
  (weightedPathProbeEntries ls cut).map (fun a => pathBoolWeight (decide (cut < D))*a)

theorem effectivePathEndpoint_exact_prefix_sum (D : ℝ) (ls : List EffectivePathStep) (cut : ℝ) :
    let ps := fullEffectivePathPrefixes D ls cut
    pathBoolWeight (effectivePathEndpoint D ls cut) =
      ∑ k : Fin ps.length, (-1:ℝ)^k.val*ps.get k := by
  intro ps
  rw [← alternatingPathSum_eq_finSum]
  simp only [effectivePathEndpoint,pathBoolWeight_and,normalizedEffectivePath_eq_alternating,
    ps,fullEffectivePathPrefixes,alternatingPathSum_map_mul]

structure SeparatedEffectivePath (L : ℕ) where
  spokeDeaths : Fin (L+1) → ℝ
  factorMarks : Fin L → ℝ
  sideDeaths : Fin L → ℝ

def SeparatedEffectivePath.leftSteps {L : ℕ} (P : SeparatedEffectivePath L) :
    List EffectivePathStep :=
  List.ofFn (fun j : Fin L => ⟨P.factorMarks j,P.spokeDeaths j.succ,P.sideDeaths j⟩)

def SeparatedEffectivePath.rightSteps {L : ℕ} (P : SeparatedEffectivePath L) :
    List EffectivePathStep :=
  List.ofFn (fun j : Fin L => ⟨P.factorMarks j.rev,P.spokeDeaths j.rev.castSucc,P.sideDeaths j.rev⟩)

theorem separated_path_both_endpoints_exact_prefix_sums {L : ℕ}
    (P : SeparatedEffectivePath L) (s t : ℝ) :
    let l := fullEffectivePathPrefixes (P.spokeDeaths 0) P.leftSteps s
    let r := fullEffectivePathPrefixes (P.spokeDeaths (Fin.last L)) P.rightSteps t
    l.length = L+1 ∧ r.length = L+1 ∧
    pathBoolWeight (effectivePathEndpoint (P.spokeDeaths 0) P.leftSteps s) =
      (∑ k : Fin l.length, (-1:ℝ)^k.val*l.get k) ∧
    pathBoolWeight (effectivePathEndpoint (P.spokeDeaths (Fin.last L)) P.rightSteps t) =
      (∑ k : Fin r.length, (-1:ℝ)^k.val*r.get k) := by
  intro l r
  refine ⟨?_,?_,effectivePathEndpoint_exact_prefix_sum _ _ _,
    effectivePathEndpoint_exact_prefix_sum _ _ _⟩
  · simp only [l,fullEffectivePathPrefixes,List.length_map,weightedPathProbeEntries_length,
      SeparatedEffectivePath.leftSteps,List.length_ofFn]
  · simp only [r,fullEffectivePathPrefixes,List.length_map,weightedPathProbeEntries_length,
      SeparatedEffectivePath.rightSteps,List.length_ofFn]

end
end JSP960.TrueFourCycle

