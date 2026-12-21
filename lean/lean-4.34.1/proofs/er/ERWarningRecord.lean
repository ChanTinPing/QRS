module

public import ERWarningPort
@[expose] public section

/-! Mark each port by its two directed histories and letters. The
first direction points outwards. Only the letters are sampled here. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical

variable {k n : ℕ} {J : Type} (hk : 2 ≤ k)

abbrev Half (J : Type) (k : ℕ) := J × Option (Fin k)
abbrev Tag (J : Type) (k : ℕ) := Half J k × Half J k

def send (a : Tag J k) := a.1.2
def side (a : Tag J k) := a.2.1
def blanks (i j : J) : Tag J k := ((i,none),(j,none))

def record (inc out : Fin n → J) (w : Word k n) (b : Fin n) : PortPool.Letter (Tag J k) k :=
  ⟨w b, outgoing w b, ((out b,outgoing w b),(inc b,w b))⟩

theorem justify (a : Tag J k) (h : emptyPort Prod.swap send a) :
    a = blanks a.1.1 a.2.1 := by
  rcases a with ⟨⟨i,x⟩,j,y⟩
  change x = none ∧ y = none at h
  simp [blanks,h.1,h.2]

theorem record_remaining (inc out : Fin n → J) (w : Word k n) :
    remaining (record inc out w) = physicalMissing w := by
  apply Finset.ext
  intro a
  exact ⟨fun h => (mem_missing w a).mpr (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨mem_univ _,(mem_missing w a).mp h⟩⟩

variable [Fintype J]

def marked (u : Inputs n) (inc out : Fin n → J) :=
  SATGraph.push (conditional hk u) (record inc out)

theorem marked_legal (u : Inputs n) (inc out : Fin n → J)
    (w) (h : (marked hk u inc out).w w ≠ 0) :
    (∀ b, decoded Prod.swap send (w b)) ∧ Macro.legal
      (fun b => (w b).incoming) (fun b => (w b).outgoing) := by
  change (∑ x, (conditional hk u).w x * (SATGraph.atom (record inc out x)).w w) ≠ 0 at h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp,he⟩ := mul_ne_zero_iff.mp hx
  have eq : record inc out x = w := by
    by_contra hn
    simp [SATGraph.atom,hn] at he
  subst w
  exact ⟨fun _ => ⟨rfl,rfl⟩,legal hk hp⟩

def portMass (a : Tag J k) (s t : UnitInterval) (i j : J) :=
  if i = a.1.1 ∧ j = a.2.1 then omega hk s t a.1.2 a.2.2 else 0

omit [Fintype J] in
theorem portMass_rev (a : Tag J k) (s t : UnitInterval) (i j : J) :
    portMass hk a.swap s t i j = portMass hk a t s j i := by
  simp only [portMass,Prod.swap,omega_rev hk s t,and_comm]

theorem marked_port (u : Inputs (n+1)) (inc out : Fin (n+1) → J)
    (b : Fin (n+1)) (a : Tag J k) :
    avg (marked hk u inc out) (fun w => if (w b).tag = a then 1 else 0) =
      portMass hk a (message hk (tail b u)) (u b) (out b) (inc b) := by
  rw [marked,SATGraph.avg_push,portMass,← port_exact]
  rcases a with ⟨⟨i,x⟩,j,y⟩
  by_cases ho : out b = i <;> by_cases hi : inc b = j <;> simp [record,ho,hi]

omit [Fintype J] in
theorem portMass_blanks (s t : UnitInterval) (i j p q : J) :
    let a := (if p = i then s.val else 0) * (if q = j then t.val else 0)
    a ≤ portMass hk (blanks i j) s t p q ∧ portMass hk (blanks i j) s t p q ≤ 2*a := by
  dsimp only
  by_cases ho : p = i
  · by_cases hi : q = j
    · simp [portMass,blanks,omega,theta_blank,compatible,ho,hi]
      have hp := q_pos hk s t
      have nn := mul_nonneg s.property.1 t.property.1
      constructor
      · exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right nn (q_range hk s t).2)
      · rw [div_le_iff₀ hp]
        linarith only [mul_le_mul_of_nonneg_left (q_range hk s t).1 nn]
    simp [portMass,blanks,hi]
  simp [portMass,blanks,ho]

#print axioms marked_port
#print axioms marked_legal
end Response.ERLower.WordKernel
