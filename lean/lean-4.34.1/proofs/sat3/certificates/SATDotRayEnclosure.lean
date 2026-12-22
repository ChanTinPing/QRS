module

public import SATDotRayLedger
public import SATDotRayPTest0
public import SATDotRayPTest12
public import SATDotRayPTest24
public import SATDotRayPTest36
public import SATDotRayPTest48
public import SATDotRayPTest60
public import SATDotRayPTest72
public import SATDotRayPTest84
public import SATDotRayPTest96
public import SATDotRayPTest108
public import SATDotRayPTest120
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem allP : ∀ k, k < 124 → ptestRow V k := by
  have h : ∀ k, 0 ≤ k → k < 124 → ptestRow V k := by
    intro n hn hu
    by_cases h0 : n < 12
    · exact goodP0 n (by omega) h0
    by_cases h12 : n < 24
    · exact goodP12 n (by omega) h12
    by_cases h24 : n < 36
    · exact goodP24 n (by omega) h24
    by_cases h36 : n < 48
    · exact goodP36 n (by omega) h36
    by_cases h48 : n < 60
    · exact goodP48 n (by omega) h48
    by_cases h60 : n < 72
    · exact goodP60 n (by omega) h60
    by_cases h72 : n < 84
    · exact goodP72 n (by omega) h72
    by_cases h84 : n < 96
    · exact goodP84 n (by omega) h84
    by_cases h96 : n < 108
    · exact goodP96 n (by omega) h96
    by_cases h108 : n < 120
    · exact goodP108 n (by omega) h108
    by_cases h120 : n < 124
    · exact goodP120 n (by omega) h120
    omega
  exact fun k => h k (Nat.zero_le k)
theorem actual : Enclosure (pm V) (nm W) := by
  apply assemblyOfChecks verified Arms.minusRow_initial actualSeed _ base_neg allP goodN
  exact base_pos
#print axioms actual
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
