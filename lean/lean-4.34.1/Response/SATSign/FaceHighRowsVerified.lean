module

public import Response.SATSign.FaceHighGridCertificate
public import Response.SATModel.Certified
@[expose] public section

namespace Response.SATSign.WarningGrid
open Response.SATModel.Field
open Response.ER (Law)

theorem kUnits_verified {d : ℝ} {P : Law}
    (hd : d∈Rates) (hP : P∈Response.SATModel.Field.Box)
    {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    (kUnits t:ℝ)/rowScale≤highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t :=
  kUnits_le_actual Mesh.verified_accurate hd hP ht ht'

#print axioms kUnits_verified
end Response.SATSign.WarningGrid
