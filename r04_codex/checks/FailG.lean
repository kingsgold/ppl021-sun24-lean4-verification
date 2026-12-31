import Range
open Sun24.R03 Sun24.R04
example : G (16^2*1724) := by
  rw [(towers23 (m:=1724) (by decide) (by decide) 2).2.1]
  decide
