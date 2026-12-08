import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `228..265` (38 hosts). -/
theorem shard07_ok : checkHostRange 228 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
