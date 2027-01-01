module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # Pass-1 High-Deviation P7-Corner Boxes (6 Boxes) -/

namespace Paley7Inducibility.Bernstein

def exact4_1234Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 1, B3 := 2, A4 := 2, B4 := 3, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact4_1234_ok : checkPass1Box exact4_1234Box 306 1 198 = true := by decide +kernel

def exact4_1235Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 1, B3 := 2, A4 := 3, B4 := 4, A5 := 1, B5 := 2, A6 := 0, B6 := 1 }
theorem exact4_1235_ok : checkPass1Box exact4_1235Box 306 1 198 = true := by decide +kernel

def exact4_1245Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 2, B4 := 3, A5 := 1, B5 := 2, A6 := 0, B6 := 1 }
theorem exact4_1245_ok : checkPass1Box exact4_1245Box 306 1 198 = true := by decide +kernel

def exact4_1256Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 1, B5 := 2, A6 := 1, B6 := 2 }
theorem exact4_1256_ok : checkPass1Box exact4_1256Box 307 1 199 = true := by decide +kernel

def exact5Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 1, B3 := 2, A4 := 2, B4 := 3, A5 := 1, B5 := 2, A6 := 0, B6 := 1 }
theorem exact5_ok : checkPass1Box exact5Box 309 1 209 = true := by decide +kernel

def exact6Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 1, B3 := 2, A4 := 2, B4 := 3, A5 := 1, B5 := 2, A6 := 1, B6 := 2 }
theorem exact6_ok : checkPass1Box exact6Box 1249 4 219 = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
