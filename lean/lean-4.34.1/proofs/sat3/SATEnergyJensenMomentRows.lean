module

public import SATEnergyJensenMomentPolynomial
public import SATEnergyJensenEnvelopeNumeric
public import Response.SATModel.PriorCap
@[expose] public section

/-! Exact rational coefficient checks for the one-moment squared field
witness. All 27 rows read the already-certified stationary moment box;
the positivity of each unsigned monomial lets us choose the endpoint
by the parity of its exponent. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT Response.SATSign
namespace Response.SATModel.EnergyBridge

def jensenOrbitRow (i : ℕ) : ℕ×ℤ×ℤ := orbitRows.getD (i-1) (0,0,0)

def jensenLoR (i : ℕ) : ℚ := (jensenOrbitRow i).2.1/10000000000
def jensenHiR (i : ℕ) : ℚ := (jensenOrbitRow i).2.2/10000000000

def jensenBoundR (r i : ℕ) : ℚ := if r%2=0 then jensenLoR i else jensenHiR i

def jensenCoeffR (j k r : ℕ) : ℚ :=
  ((j:ℚ)+1)*((j:ℚ)+2)*((j:ℚ)+3)/2*(6332/10000:ℚ)^3*
    ((j+k+3).choose k:ℚ)*(1-(6332/10000:ℚ))^k*
    (-1:ℚ)^r*((k+2).choose r:ℚ)/((j+r+1:ℕ):ℚ)

def jensenLowerR (j : ℕ) : ℚ :=
  ∑ k∈range 8,∑ r∈range (k+3),jensenCoeffR j k r*jensenBoundR r (j+r+1)

def jensenOrdR (j : ℕ) : ℚ :=
  (∑ i∈range (j+1),jensenHiR (i+1))-((j:ℚ)+1)*jensenLoR (j+2)

def jensenRowsNano : List ℕ := [64503260,83739345,88512227,87900693,85237928,81947093,78736932,76044193,74226553,70112676,66260454,62766093,59585468,56680608,54018923,51572442,49317111,47232183,45299699,43504064,41831687,40270677,38810593,37442234,36157465,34949073,33810632]
def jensenRowR (j : ℕ) : ℚ := (jensenRowsNano.getD j 0:ℚ)/1000000000

def jensenRowDemand (j : ℕ) : ℚ :=
  (jensenOrdR j+(308/1000:ℚ)*(1-max 0 (jensenLowerR j)))*jensenHiR (j+2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem jensenRowsChecked : ∀ j : Fin 27, jensenRowDemand j.val≤jensenRowR j.val := by
  decide +kernel

theorem jensenOrbit_mem : ∀ i : Fin 36,
    jensenOrbitRow (i.val+1)∈orbitRows ∧ (jensenOrbitRow (i.val+1)).1=i.val+1 := by
  decide +kernel

theorem jensenMomentBounds (ρ : Law) (hp : ρ∈Response.SATModel.Field.Box)
    (i : ℕ) (hi : 1 ≤ i) (hI : i ≤ 36) :
    (jensenLoR i:ℝ)≤moment ρ i ∧ moment ρ i≤(jensenHiR i:ℝ) := by
  obtain ⟨hm,he⟩ := jensenOrbit_mem ⟨i-1,by omega⟩
  rw [show i-1+1=i by omega] at hm he
  have hb := Response.SATModel.Field.endpoints hp hm
  rw [he] at hb
  unfold jensenLoR jensenHiR
  push_cast
  constructor <;> linarith only [hb.1,hb.2]

#print axioms jensenRowsChecked
#print axioms jensenMomentBounds
end Response.SATModel.EnergyBridge