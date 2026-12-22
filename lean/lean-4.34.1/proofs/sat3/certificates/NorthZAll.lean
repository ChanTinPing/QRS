module

public import NorthProofZ0
public import NorthProofZ20
public import NorthProofZ40
public import NorthProofZ60
public import NorthProofZ80
public import NorthProofZ100
public import NorthProofZ120
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem zProof : agree 0 121 := (join_agree (join_agree blockZ0 (join_agree blockZ1 blockZ2)) (join_agree (join_agree blockZ3 blockZ4) (join_agree blockZ5 blockZ6)))
#print axioms zProof
end NorthCert.Kernel
