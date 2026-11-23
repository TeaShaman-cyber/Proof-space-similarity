import ProofDist
open Lean Meta

/-! Writes `export/proofs.json` (run from the project root):
    lake env lean ProofDist/RunExport.lean -/
#eval PD.Export.run "export/proofs.json"
