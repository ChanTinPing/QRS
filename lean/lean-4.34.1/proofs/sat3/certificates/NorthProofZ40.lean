module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ40 : agree 40 41 := leaf_agree (by decide +kernel)
theorem stepZ41 : agree 41 42 := leaf_agree (by decide +kernel)
theorem stepZ42 : agree 42 43 := leaf_agree (by decide +kernel)
theorem stepZ43 : agree 43 44 := leaf_agree (by decide +kernel)
theorem stepZ44 : agree 44 45 := leaf_agree (by decide +kernel)
theorem stepZ45 : agree 45 46 := leaf_agree (by decide +kernel)
theorem stepZ46 : agree 46 47 := leaf_agree (by decide +kernel)
theorem stepZ47 : agree 47 48 := leaf_agree (by decide +kernel)
theorem stepZ48 : agree 48 49 := leaf_agree (by decide +kernel)
theorem stepZ49 : agree 49 50 := leaf_agree (by decide +kernel)
theorem stepZ50 : agree 50 51 := leaf_agree (by decide +kernel)
theorem stepZ51 : agree 51 52 := leaf_agree (by decide +kernel)
theorem stepZ52 : agree 52 53 := leaf_agree (by decide +kernel)
theorem stepZ53 : agree 53 54 := leaf_agree (by decide +kernel)
theorem stepZ54 : agree 54 55 := leaf_agree (by decide +kernel)
theorem stepZ55 : agree 55 56 := leaf_agree (by decide +kernel)
theorem stepZ56 : agree 56 57 := leaf_agree (by decide +kernel)
theorem stepZ57 : agree 57 58 := leaf_agree (by decide +kernel)
theorem stepZ58 : agree 58 59 := leaf_agree (by decide +kernel)
theorem stepZ59 : agree 59 60 := leaf_agree (by decide +kernel)
theorem blockZ2 : agree 40 60 := (join_agree (join_agree (join_agree (join_agree stepZ40 stepZ41) (join_agree stepZ42 (join_agree stepZ43 stepZ44))) (join_agree (join_agree stepZ45 stepZ46) (join_agree stepZ47 (join_agree stepZ48 stepZ49)))) (join_agree (join_agree (join_agree stepZ50 stepZ51) (join_agree stepZ52 (join_agree stepZ53 stepZ54))) (join_agree (join_agree stepZ55 stepZ56) (join_agree stepZ57 (join_agree stepZ58 stepZ59)))))
#print axioms blockZ2
end NorthCert.Kernel
