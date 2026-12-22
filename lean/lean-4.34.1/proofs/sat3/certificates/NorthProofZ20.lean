module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ20 : agree 20 21 := leaf_agree (by decide +kernel)
theorem stepZ21 : agree 21 22 := leaf_agree (by decide +kernel)
theorem stepZ22 : agree 22 23 := leaf_agree (by decide +kernel)
theorem stepZ23 : agree 23 24 := leaf_agree (by decide +kernel)
theorem stepZ24 : agree 24 25 := leaf_agree (by decide +kernel)
theorem stepZ25 : agree 25 26 := leaf_agree (by decide +kernel)
theorem stepZ26 : agree 26 27 := leaf_agree (by decide +kernel)
theorem stepZ27 : agree 27 28 := leaf_agree (by decide +kernel)
theorem stepZ28 : agree 28 29 := leaf_agree (by decide +kernel)
theorem stepZ29 : agree 29 30 := leaf_agree (by decide +kernel)
theorem stepZ30 : agree 30 31 := leaf_agree (by decide +kernel)
theorem stepZ31 : agree 31 32 := leaf_agree (by decide +kernel)
theorem stepZ32 : agree 32 33 := leaf_agree (by decide +kernel)
theorem stepZ33 : agree 33 34 := leaf_agree (by decide +kernel)
theorem stepZ34 : agree 34 35 := leaf_agree (by decide +kernel)
theorem stepZ35 : agree 35 36 := leaf_agree (by decide +kernel)
theorem stepZ36 : agree 36 37 := leaf_agree (by decide +kernel)
theorem stepZ37 : agree 37 38 := leaf_agree (by decide +kernel)
theorem stepZ38 : agree 38 39 := leaf_agree (by decide +kernel)
theorem stepZ39 : agree 39 40 := leaf_agree (by decide +kernel)
theorem blockZ1 : agree 20 40 := (join_agree (join_agree (join_agree (join_agree stepZ20 stepZ21) (join_agree stepZ22 (join_agree stepZ23 stepZ24))) (join_agree (join_agree stepZ25 stepZ26) (join_agree stepZ27 (join_agree stepZ28 stepZ29)))) (join_agree (join_agree (join_agree stepZ30 stepZ31) (join_agree stepZ32 (join_agree stepZ33 stepZ34))) (join_agree (join_agree stepZ35 stepZ36) (join_agree stepZ37 (join_agree stepZ38 stepZ39)))))
#print axioms blockZ1
end NorthCert.Kernel
