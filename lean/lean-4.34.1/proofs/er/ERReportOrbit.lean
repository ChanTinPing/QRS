module

public import ERReportCut
public import Response.SATGraph.Occupancy
@[expose] public section

/-! The offset removed with the named star is counted in the actual
unoriented-request alphabet, including the doubled self-reversing
letters. The orbit histogram is the pushforward of the original iid
oriented requests, not an independently invented list. -/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A]

def orbitSet (rev : A → A) (a : A) : Finset A := {a,rev a}

abbrev RequestOrbit (rev : A → A) := Set.range (orbitSet rev)

def orbitOf (rev : A → A) (a : A) : RequestOrbit rev := ⟨orbitSet rev a,⟨a,rfl⟩⟩

def orbitLaw (p : Probe.Law A) (rev : A → A) : Probe.Law (RequestOrbit rev) :=
  push p (orbitOf rev)

theorem orbitLaw_floor (p : Probe.Law A) (rev : A → A) {p₀ : ℝ}
    (hp : ∀ a, p₀ ≤ p.w a) (o : RequestOrbit rev) :
    p₀ ≤ (orbitLaw p rev).w o := by
  obtain ⟨a,ha⟩ := o.property
  have he : orbitOf rev a = o := Subtype.ext ha
  refine (hp a).trans ?_
  unfold orbitLaw push mix avg
  have hm := single_le_sum (f := fun x : A => p.w x * (atom (orbitOf rev x)).w o)
    (fun x _ => mul_nonneg (p.nonneg x) ((atom (orbitOf rev x)).nonneg o)) (mem_univ a)
  simpa only [he, atom, ite_true, mul_one] using hm

def orbitNeed (rev : A → A) (o : RequestOrbit rev) (s : A) : ℕ :=
  if s ∈ o.val then if o.val.card = 1 then 2 else 1 else 0

omit [Fintype A] in
theorem orbitNeed_eq (rev : A → A) (x s : A) :
    orbitNeed rev (orbitOf rev x) s =
      (if x = s then 1 else 0) + (if rev x = s then 1 else 0) := by
  change (if s ∈ orbitSet rev x then if (orbitSet rev x).card = 1 then 2 else 1 else 0) = _
  have hmem : s ∈ orbitSet rev x ↔ x = s ∨ rev x = s := by simp [orbitSet,eq_comm]
  simp only [hmem]
  by_cases hx : rev x = x
  · have hc : (orbitSet rev x).card = 1 := by simp [orbitSet,hx]
    simp only [hc,hx]
    by_cases h : x = s <;> simp [h]
  · have hcard : (orbitSet rev x).card = 2 := by
      unfold orbitSet
      rw [card_insert_of_notMem]
      · simp
      · simpa using Ne.symm hx
    simp only [hcard]
    by_cases h₁ : x = s <;> by_cases h₂ : rev x = s
    · exact False.elim (hx (h₂.trans h₁.symm))
    · subst s
      simp [hx]
    · simp [h₁,h₂]
    · simp [h₁,h₂]

omit [Fintype A] in
theorem actual_request_demand {J : Type} [Fintype J] (rev : A → A)
    (hr : Function.Involutive rev) (a : J → A) (s : A) :
    Pairing.demand rev (Pairing.asks rev a) s =
      ∑ j, orbitNeed rev (orbitOf rev (a j)) s := by
  unfold Pairing.demand Pairing.Requests
  rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, orbitNeed_eq]
  simp [Pairing.asks,hr _,add_comm]

theorem actual_orbit_offset (p : Probe.Law A) (rev : A → A) (n : ℕ)
    (offset : List (RequestOrbit rev)) (F : Counts (RequestOrbit rev) → ℝ)
    {p₀ B : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) (hF : ∀ c, |F c| ≤ B) :
    |avg (iid p (Fin (n+offset.length))) (fun r =>
        F (vector (List.ofFn (orbitOf rev ∘ r)) - vector offset)) -
      avg (iid p (Fin n)) (fun r => F (vector (List.ofFn (orbitOf rev ∘ r))))| ≤
      (offset.length : ℝ) * (B / Real.sqrt (((n:ℝ)+1)*p₀)) := by
  have hh := iid_delete_offset (orbitLaw p rev) n offset F hp (orbitLaw_floor p rev hp₀) hF
  unfold orbitLaw at hh
  rw [← push_iid, ← push_iid] at hh
  simpa only [avg_push] using hh

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_request_demand
#print axioms Response.ERLower.ReportFixed.actual_orbit_offset
