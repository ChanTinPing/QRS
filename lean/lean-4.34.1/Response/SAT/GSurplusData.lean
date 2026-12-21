module

public import Response.SAT.GData
public import Response.SATModel.Samples
@[expose] public section

/-! Exact 13-row reference check on the geometric 84-atom law.
Round occurrences of a and b outwards separately, before raising
any ratio to a power. Input weights are never rounded. -/
namespace Response.SAT.Disk.Geo
namespace Surplus
open Response.SATModel.Field.Mesh (small)

def N : ℕ := 10^10
def scaleWt : ℕ := 10^18
def grid (k : ℕ) := (N*31^k)/32^k

def charge (i : ℕ) (x y z : ℕ × ℕ) :=
  let a := grid x.1
  let b := grid y.1
  let D := 100*a*N+(N-(a+1))*z.1*b
  let R := (a+1)*(100*N-z.1*b)
  (x.2*y.2*z.2*100*(a+1)*(b+1)*unit*R^i)/(scaleWt^2*10000*D*D^i)+1

def cost (i : ℕ) : ℕ :=
  (probes.map fun z => (small.map fun x => (small.map fun y => charge i x y z).sum).sum).sum

def verify (i : ℕ) : Prop :=
  1280036 * caps.getD i 0 * (cost i + 27690000 * (i+1)) * (10000*10000*100^i)
    ≤ 9036 * lower i * (100000*10^10*unit)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem row0 : verify 0 := by unfold verify; decide +kernel
theorem row1 : verify 1 := by unfold verify; decide +kernel
theorem row2 : verify 2 := by unfold verify; decide +kernel
theorem row3 : verify 3 := by unfold verify; decide +kernel
theorem row4 : verify 4 := by unfold verify; decide +kernel
theorem row5 : verify 5 := by unfold verify; decide +kernel
theorem row6 : verify 6 := by unfold verify; decide +kernel
theorem row7 : verify 7 := by unfold verify; decide +kernel
theorem row8 : verify 8 := by unfold verify; decide +kernel
theorem row9 : verify 9 := by unfold verify; decide +kernel
theorem row10 : verify 10 := by unfold verify; decide +kernel
theorem row11 : verify 11 := by unfold verify; decide +kernel
theorem row12 : verify 12 := by unfold verify; decide +kernel
theorem passed : ∀ i : Fin 13, verify i.val
  | ⟨0,_⟩ => row0
  | ⟨1,_⟩ => row1
  | ⟨2,_⟩ => row2
  | ⟨3,_⟩ => row3
  | ⟨4,_⟩ => row4
  | ⟨5,_⟩ => row5
  | ⟨6,_⟩ => row6
  | ⟨7,_⟩ => row7
  | ⟨8,_⟩ => row8
  | ⟨9,_⟩ => row9
  | ⟨10,_⟩ => row10
  | ⟨11,_⟩ => row11
  | ⟨12,_⟩ => row12
  | ⟨n+13,h⟩ => by omega

theorem grid_ok : ∀ x ∈ small, 0 < grid x.1 := by decide +kernel

end Surplus
end Response.SAT.Disk.Geo
