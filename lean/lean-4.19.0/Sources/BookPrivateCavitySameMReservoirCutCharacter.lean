module

public import BookPrivateCavitySameMReservoirSigns
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def incidenceDegree (endpoints : E→Finset V) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => v∈endpoints e).card

theorem incidenceBoundary_odd (endpoints : E→Finset V) (S : Finset E) (v : V) :
    v∈incidenceBoundary endpoints S ↔ incidenceDegree endpoints S v % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [incidenceBoundary,incidenceDegree]
  | insert e S he ih =>
      unfold incidenceBoundary at ih ⊢
      rw [Finset.fold_insert he,Finset.mem_symmDiff]
      unfold incidenceDegree at ih ⊢
      rw [Finset.filter_insert]
      by_cases h : v∈endpoints e
      · simp only [h,true_and,not_true_eq_false,and_false,or_false,if_true,ih]
        rw [Finset.card_insert_of_not_mem (fun hin => he (Finset.mem_filter.mp hin).1)]
        omega
      · simp [h,ih]

omit [DecidableEq E] in
theorem signActivity_edge_cut {R : Type*} [CommRing R]
    (endpoints : E→Finset V) (s : V→Bool) (z : E→R) (e : E) (u v : V)
    (hedge : endpoints e={u,v}) (huv : u≠v) :
    signActivity endpoints s z e=if s u=s v then z e else -z e := by
  rw [signActivity,hedge,Finset.prod_insert (by simpa using huv),Finset.prod_singleton]
  rcases Bool.eq_false_or_eq_true (s u) with hu|hu <;>
    rcases Bool.eq_false_or_eq_true (s v) with hv|hv <;> simp [hu,hv]

theorem two_endpoint_boundary_even (endpoints : E→Finset V) (S : Finset E)
    (h : ∀ e∈S,(endpoints e).card=2) :
    colorChar (incidenceBoundary endpoints S) (fun _ => false)=1 := by
  rw [incidenceBoundary_toggle]
  apply Finset.prod_eq_one
  intro e he
  simp [colorChar,boolSign,h e he]

end JSP960.BookPrivateCavity.SameM.Reservoir
