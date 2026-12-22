module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ120 : agree 120 121 := leaf_agree (by decide +kernel)
theorem blockZ6 : agree 120 121 := stepZ120
#print axioms blockZ6
end NorthCert.Kernel
