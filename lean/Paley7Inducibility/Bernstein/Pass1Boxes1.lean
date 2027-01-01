module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # Pass-1 Non-P7 Half-Cube Orbits (5 Boxes) -/

namespace Paley7Inducibility.Bernstein

def nonP7_0Box : BoxSpec := { K := 2, A0 := 0, B0 := 1, A1 := 0, B1 := 1, A2 := 0, B2 := 1, A3 := 0, B3 := 1, A4 := 0, B4 := 1, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem nonP7_0_ok : checkPass1Box nonP7_0Box 309 1 214 = true := by decide +kernel

def nonP7_1Box : BoxSpec := { K := 2, A0 := 1, B0 := 2, A1 := 0, B1 := 1, A2 := 0, B2 := 1, A3 := 0, B3 := 1, A4 := 0, B4 := 1, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem nonP7_1_ok : checkPass1Box nonP7_1Box 309 1 214 = true := by decide +kernel

def nonP7_3Box : BoxSpec := { K := 2, A0 := 1, B0 := 2, A1 := 1, B1 := 2, A2 := 0, B2 := 1, A3 := 0, B3 := 1, A4 := 0, B4 := 1, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem nonP7_3_ok : checkPass1Box nonP7_3Box 309 1 214 = true := by decide +kernel

def nonP7_7Box : BoxSpec := { K := 2, A0 := 1, B0 := 2, A1 := 1, B1 := 2, A2 := 1, B2 := 2, A3 := 0, B3 := 1, A4 := 0, B4 := 1, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem nonP7_7_ok : checkPass1Box nonP7_7Box 309 1 214 = true := by decide +kernel

def nonP7_13Box : BoxSpec := { K := 2, A0 := 1, B0 := 2, A1 := 0, B1 := 1, A2 := 1, B2 := 2, A3 := 1, B3 := 2, A4 := 0, B4 := 1, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem nonP7_13_ok : checkPass1Box nonP7_13Box 309 1 214 = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
