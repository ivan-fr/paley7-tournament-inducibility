module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # P7-Corner Shell Boxes on V: Exact 3 (4 Boxes) -/

namespace Paley7Inducibility.Bernstein

def exact3_123Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 1, B3 := 2, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact3_123_ok : checkShellVBox exact3_123Box = true := by decide +kernel

def exact3_124Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 2, B4 := 3, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem exact3_124_ok : checkShellVBox exact3_124Box = true := by decide +kernel

def exact3_125Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 1, B5 := 2, A6 := 0, B6 := 1 }
theorem exact3_125_ok : checkShellVBox exact3_125Box = true := by decide +kernel

def exact3_126Box : BoxSpec := { K := 4, A0 := 0, B0 := 4, A1 := 2, B1 := 3, A2 := 2, B2 := 3, A3 := 0, B3 := 1, A4 := 3, B4 := 4, A5 := 0, B5 := 1, A6 := 1, B6 := 2 }
theorem exact3_126_ok : checkShellVBox exact3_126Box = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
