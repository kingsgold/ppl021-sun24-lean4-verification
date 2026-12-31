import Windows

namespace Sun24.R04
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem m0 : Window 0 3 50 := by unfold Window; decide +kernel
theorem m1 : Window 1 9 92 := by unfold Window; decide +kernel
theorem m2 : Window 2 12 115 := by unfold Window; decide +kernel
theorem m3 : Window 3 17 148 := by unfold Window; decide +kernel
theorem m4 : Window 4 21 174 := by unfold Window; decide +kernel
theorem m5 : Window 5 21 176 := by unfold Window; decide +kernel
theorem m6 : Window 6 21 179 := by unfold Window; decide +kernel
theorem m7 : Window 7 21 180 := by unfold Window; decide +kernel

end Sun24.R04
