import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `76..113` (38 hosts). -/
theorem shard03_ok : checkHostRange 76 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
