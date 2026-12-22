module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ80 : agree 80 81 := leaf_agree (by decide +kernel)
theorem stepZ81 : agree 81 82 := leaf_agree (by decide +kernel)
theorem stepZ82 : agree 82 83 := leaf_agree (by decide +kernel)
theorem stepZ83 : agree 83 84 := leaf_agree (by decide +kernel)
theorem stepZ84 : agree 84 85 := leaf_agree (by decide +kernel)
theorem stepZ85 : agree 85 86 := leaf_agree (by decide +kernel)
theorem stepZ86 : agree 86 87 := leaf_agree (by decide +kernel)
theorem stepZ87 : agree 87 88 := leaf_agree (by decide +kernel)
theorem stepZ88 : agree 88 89 := leaf_agree (by decide +kernel)
theorem stepZ89 : agree 89 90 := leaf_agree (by decide +kernel)
theorem stepZ90 : agree 90 91 := leaf_agree (by decide +kernel)
theorem stepZ91 : agree 91 92 := leaf_agree (by decide +kernel)
theorem stepZ92 : agree 92 93 := leaf_agree (by decide +kernel)
theorem stepZ93 : agree 93 94 := leaf_agree (by decide +kernel)
theorem stepZ94 : agree 94 95 := leaf_agree (by decide +kernel)
theorem stepZ95 : agree 95 96 := leaf_agree (by decide +kernel)
theorem stepZ96 : agree 96 97 := leaf_agree (by decide +kernel)
theorem stepZ97 : agree 97 98 := leaf_agree (by decide +kernel)
theorem stepZ98 : agree 98 99 := leaf_agree (by decide +kernel)
theorem stepZ99 : agree 99 100 := leaf_agree (by decide +kernel)
theorem blockZ4 : agree 80 100 := (join_agree (join_agree (join_agree (join_agree stepZ80 stepZ81) (join_agree stepZ82 (join_agree stepZ83 stepZ84))) (join_agree (join_agree stepZ85 stepZ86) (join_agree stepZ87 (join_agree stepZ88 stepZ89)))) (join_agree (join_agree (join_agree stepZ90 stepZ91) (join_agree stepZ92 (join_agree stepZ93 stepZ94))) (join_agree (join_agree stepZ95 stepZ96) (join_agree stepZ97 (join_agree stepZ98 stepZ99)))))
#print axioms blockZ4
end NorthCert.Kernel
