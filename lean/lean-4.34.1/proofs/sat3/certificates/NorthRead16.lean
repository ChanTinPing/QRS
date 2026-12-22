module

public import NorthKernelNat
public import NorthZView
public import NorthBlock16
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open Response.SATSign.Middle.NorthFinite
namespace NorthCert.Kernel
namespace Read16
def part0 : List ℕ := [Block16.z512]
theorem hit0 : allRows (fastLower (coeff 2) (coeff 0) zView) 512 part0 := by decide +kernel
def part1 : List ℕ := [Block16.z513]
theorem hit1 : allRows (fastLower (coeff 2) (coeff 0) zView) 513 part1 := by decide +kernel
def part2 : List ℕ := [Block16.z514]
theorem hit2 : allRows (fastLower (coeff 2) (coeff 0) zView) 514 part2 := by decide +kernel
def part3 : List ℕ := [Block16.z515]
theorem hit3 : allRows (fastLower (coeff 2) (coeff 0) zView) 515 part3 := by decide +kernel
def part4 : List ℕ := [Block16.z516]
theorem hit4 : allRows (fastLower (coeff 2) (coeff 0) zView) 516 part4 := by decide +kernel
def part5 : List ℕ := [Block16.z517]
theorem hit5 : allRows (fastLower (coeff 2) (coeff 0) zView) 517 part5 := by decide +kernel
def part6 : List ℕ := [Block16.z518]
theorem hit6 : allRows (fastLower (coeff 2) (coeff 0) zView) 518 part6 := by decide +kernel
def part7 : List ℕ := [Block16.z519]
theorem hit7 : allRows (fastLower (coeff 2) (coeff 0) zView) 519 part7 := by decide +kernel
def part8 : List ℕ := [Block16.z520]
theorem hit8 : allRows (fastLower (coeff 2) (coeff 0) zView) 520 part8 := by decide +kernel
def part9 : List ℕ := [Block16.z521]
theorem hit9 : allRows (fastLower (coeff 2) (coeff 0) zView) 521 part9 := by decide +kernel
def part10 : List ℕ := [Block16.z522]
theorem hit10 : allRows (fastLower (coeff 2) (coeff 0) zView) 522 part10 := by decide +kernel
def part11 : List ℕ := [Block16.z523]
theorem hit11 : allRows (fastLower (coeff 2) (coeff 0) zView) 523 part11 := by decide +kernel
def part12 : List ℕ := [Block16.z524]
theorem hit12 : allRows (fastLower (coeff 2) (coeff 0) zView) 524 part12 := by decide +kernel
def part13 : List ℕ := [Block16.z525]
theorem hit13 : allRows (fastLower (coeff 2) (coeff 0) zView) 525 part13 := by decide +kernel
def part14 : List ℕ := [Block16.z526]
theorem hit14 : allRows (fastLower (coeff 2) (coeff 0) zView) 526 part14 := by decide +kernel
def part15 : List ℕ := [Block16.z527]
theorem hit15 : allRows (fastLower (coeff 2) (coeff 0) zView) 527 part15 := by decide +kernel
def part16 : List ℕ := [Block16.z528]
theorem hit16 : allRows (fastLower (coeff 2) (coeff 0) zView) 528 part16 := by decide +kernel
def part17 : List ℕ := [Block16.z529]
theorem hit17 : allRows (fastLower (coeff 2) (coeff 0) zView) 529 part17 := by decide +kernel
def part18 : List ℕ := [Block16.z530]
theorem hit18 : allRows (fastLower (coeff 2) (coeff 0) zView) 530 part18 := by decide +kernel
def part19 : List ℕ := [Block16.z531]
theorem hit19 : allRows (fastLower (coeff 2) (coeff 0) zView) 531 part19 := by decide +kernel
def part20 : List ℕ := [Block16.z532]
theorem hit20 : allRows (fastLower (coeff 2) (coeff 0) zView) 532 part20 := by decide +kernel
def part21 : List ℕ := [Block16.z533]
theorem hit21 : allRows (fastLower (coeff 2) (coeff 0) zView) 533 part21 := by decide +kernel
def part22 : List ℕ := [Block16.z534]
theorem hit22 : allRows (fastLower (coeff 2) (coeff 0) zView) 534 part22 := by decide +kernel
def part23 : List ℕ := [Block16.z535]
theorem hit23 : allRows (fastLower (coeff 2) (coeff 0) zView) 535 part23 := by decide +kernel
def part24 : List ℕ := [Block16.z536]
theorem hit24 : allRows (fastLower (coeff 2) (coeff 0) zView) 536 part24 := by decide +kernel
def part25 : List ℕ := [Block16.z537]
theorem hit25 : allRows (fastLower (coeff 2) (coeff 0) zView) 537 part25 := by decide +kernel
def part26 : List ℕ := [Block16.z538]
theorem hit26 : allRows (fastLower (coeff 2) (coeff 0) zView) 538 part26 := by decide +kernel
def part27 : List ℕ := [Block16.z539]
theorem hit27 : allRows (fastLower (coeff 2) (coeff 0) zView) 539 part27 := by decide +kernel
def part28 : List ℕ := [Block16.z540]
theorem hit28 : allRows (fastLower (coeff 2) (coeff 0) zView) 540 part28 := by decide +kernel
def part29 : List ℕ := [Block16.z541]
theorem hit29 : allRows (fastLower (coeff 2) (coeff 0) zView) 541 part29 := by decide +kernel
def part30 : List ℕ := [Block16.z542]
theorem hit30 : allRows (fastLower (coeff 2) (coeff 0) zView) 542 part30 := by decide +kernel
def part31 : List ℕ := [Block16.z543]
theorem hit31 : allRows (fastLower (coeff 2) (coeff 0) zView) 543 part31 := by decide +kernel
def tail32 : List ℕ := []
theorem ok32 : allRows (fastLower (coeff 2) (coeff 0) zView) 544 tail32 := rfl
def tail31 : List ℕ := part31 ++ tail32
theorem ok31 : allRows (fastLower (coeff 2) (coeff 0) zView) 543 tail31 := allRows_append hit31 ok32 rfl
def tail30 : List ℕ := part30 ++ tail31
theorem ok30 : allRows (fastLower (coeff 2) (coeff 0) zView) 542 tail30 := allRows_append hit30 ok31 rfl
def tail29 : List ℕ := part29 ++ tail30
theorem ok29 : allRows (fastLower (coeff 2) (coeff 0) zView) 541 tail29 := allRows_append hit29 ok30 rfl
def tail28 : List ℕ := part28 ++ tail29
theorem ok28 : allRows (fastLower (coeff 2) (coeff 0) zView) 540 tail28 := allRows_append hit28 ok29 rfl
def tail27 : List ℕ := part27 ++ tail28
theorem ok27 : allRows (fastLower (coeff 2) (coeff 0) zView) 539 tail27 := allRows_append hit27 ok28 rfl
def tail26 : List ℕ := part26 ++ tail27
theorem ok26 : allRows (fastLower (coeff 2) (coeff 0) zView) 538 tail26 := allRows_append hit26 ok27 rfl
def tail25 : List ℕ := part25 ++ tail26
theorem ok25 : allRows (fastLower (coeff 2) (coeff 0) zView) 537 tail25 := allRows_append hit25 ok26 rfl
def tail24 : List ℕ := part24 ++ tail25
theorem ok24 : allRows (fastLower (coeff 2) (coeff 0) zView) 536 tail24 := allRows_append hit24 ok25 rfl
def tail23 : List ℕ := part23 ++ tail24
theorem ok23 : allRows (fastLower (coeff 2) (coeff 0) zView) 535 tail23 := allRows_append hit23 ok24 rfl
def tail22 : List ℕ := part22 ++ tail23
theorem ok22 : allRows (fastLower (coeff 2) (coeff 0) zView) 534 tail22 := allRows_append hit22 ok23 rfl
def tail21 : List ℕ := part21 ++ tail22
theorem ok21 : allRows (fastLower (coeff 2) (coeff 0) zView) 533 tail21 := allRows_append hit21 ok22 rfl
def tail20 : List ℕ := part20 ++ tail21
theorem ok20 : allRows (fastLower (coeff 2) (coeff 0) zView) 532 tail20 := allRows_append hit20 ok21 rfl
def tail19 : List ℕ := part19 ++ tail20
theorem ok19 : allRows (fastLower (coeff 2) (coeff 0) zView) 531 tail19 := allRows_append hit19 ok20 rfl
def tail18 : List ℕ := part18 ++ tail19
theorem ok18 : allRows (fastLower (coeff 2) (coeff 0) zView) 530 tail18 := allRows_append hit18 ok19 rfl
def tail17 : List ℕ := part17 ++ tail18
theorem ok17 : allRows (fastLower (coeff 2) (coeff 0) zView) 529 tail17 := allRows_append hit17 ok18 rfl
def tail16 : List ℕ := part16 ++ tail17
theorem ok16 : allRows (fastLower (coeff 2) (coeff 0) zView) 528 tail16 := allRows_append hit16 ok17 rfl
def tail15 : List ℕ := part15 ++ tail16
theorem ok15 : allRows (fastLower (coeff 2) (coeff 0) zView) 527 tail15 := allRows_append hit15 ok16 rfl
def tail14 : List ℕ := part14 ++ tail15
theorem ok14 : allRows (fastLower (coeff 2) (coeff 0) zView) 526 tail14 := allRows_append hit14 ok15 rfl
def tail13 : List ℕ := part13 ++ tail14
theorem ok13 : allRows (fastLower (coeff 2) (coeff 0) zView) 525 tail13 := allRows_append hit13 ok14 rfl
def tail12 : List ℕ := part12 ++ tail13
theorem ok12 : allRows (fastLower (coeff 2) (coeff 0) zView) 524 tail12 := allRows_append hit12 ok13 rfl
def tail11 : List ℕ := part11 ++ tail12
theorem ok11 : allRows (fastLower (coeff 2) (coeff 0) zView) 523 tail11 := allRows_append hit11 ok12 rfl
def tail10 : List ℕ := part10 ++ tail11
theorem ok10 : allRows (fastLower (coeff 2) (coeff 0) zView) 522 tail10 := allRows_append hit10 ok11 rfl
def tail9 : List ℕ := part9 ++ tail10
theorem ok9 : allRows (fastLower (coeff 2) (coeff 0) zView) 521 tail9 := allRows_append hit9 ok10 rfl
def tail8 : List ℕ := part8 ++ tail9
theorem ok8 : allRows (fastLower (coeff 2) (coeff 0) zView) 520 tail8 := allRows_append hit8 ok9 rfl
def tail7 : List ℕ := part7 ++ tail8
theorem ok7 : allRows (fastLower (coeff 2) (coeff 0) zView) 519 tail7 := allRows_append hit7 ok8 rfl
def tail6 : List ℕ := part6 ++ tail7
theorem ok6 : allRows (fastLower (coeff 2) (coeff 0) zView) 518 tail6 := allRows_append hit6 ok7 rfl
def tail5 : List ℕ := part5 ++ tail6
theorem ok5 : allRows (fastLower (coeff 2) (coeff 0) zView) 517 tail5 := allRows_append hit5 ok6 rfl
def tail4 : List ℕ := part4 ++ tail5
theorem ok4 : allRows (fastLower (coeff 2) (coeff 0) zView) 516 tail4 := allRows_append hit4 ok5 rfl
def tail3 : List ℕ := part3 ++ tail4
theorem ok3 : allRows (fastLower (coeff 2) (coeff 0) zView) 515 tail3 := allRows_append hit3 ok4 rfl
def tail2 : List ℕ := part2 ++ tail3
theorem ok2 : allRows (fastLower (coeff 2) (coeff 0) zView) 514 tail2 := allRows_append hit2 ok3 rfl
def tail1 : List ℕ := part1 ++ tail2
theorem ok1 : allRows (fastLower (coeff 2) (coeff 0) zView) 513 tail1 := allRows_append hit1 ok2 rfl
def tail0 : List ℕ := part0 ++ tail1
theorem ok0 : allRows (fastLower (coeff 2) (coeff 0) zView) 512 tail0 := allRows_append hit0 ok1 rfl
theorem ok : allRows (fastLower (coeff 2) (coeff 0) zView) 512 Block16.rows := ok0
#print axioms ok
end Read16
end NorthCert.Kernel
