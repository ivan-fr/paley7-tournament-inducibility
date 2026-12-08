import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `152..189` (38 hosts). -/
theorem shard05_ok : checkHostRange 152 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
