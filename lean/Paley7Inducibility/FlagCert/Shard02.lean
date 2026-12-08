import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `38..75` (38 hosts). -/
theorem shard02_ok : checkHostRange 38 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
