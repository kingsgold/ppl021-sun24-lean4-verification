import Range
open Sun24.R03 Sun24.R04
example : P (16^1*1784) := by
  rw [(towers23 (m:=1784) (by decide) (by decide) 1).1]
  decide
