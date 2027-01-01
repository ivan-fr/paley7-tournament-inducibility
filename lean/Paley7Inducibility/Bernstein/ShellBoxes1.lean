module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # P7-Corner Shell Boxes on V: Exact 1 & Exact 2 (4 Boxes) -/

namespace Paley7Inducibility.Bernstein

def exact1_1Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 3, B2 := 4, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact1_1_ok : checkShellVBox exact1_1Box = true := by decide +kernel

def exact2_12Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact2_12_ok : checkShellVBox exact2_12Box = true := by decide +kernel

def exact2_13Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 3, B2 := 4, A3 := 1, B3 := 2, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact2_13_ok : checkShellVBox exact2_13Box = true := by decide +kernel

def exact2_16Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 3, B2 := 4, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 1, B6 := 2 }
theorem exact2_16_ok : checkShellVBox exact2_16Box = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
