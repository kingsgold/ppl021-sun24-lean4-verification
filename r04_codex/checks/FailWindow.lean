import Windows
open Sun24.R04
set_option exponentiation.threshold 1048576
set_option maxRecDepth 8192
example : Window 1 0 92 := by
  unfold Window
  decide
