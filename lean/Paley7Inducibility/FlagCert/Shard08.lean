import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `266..303` (38 hosts). -/
theorem shard08_ok : checkHostRange 266 38 = true := by decide

end Paley7Inducibility.FlagCert
