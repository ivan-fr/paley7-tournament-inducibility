import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `114..151` (38 hosts). -/
theorem shard04_ok : checkHostRange 114 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
