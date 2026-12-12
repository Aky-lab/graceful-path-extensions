import ExactPath.TipGapCertificate
import ExactPath.TipGapObstructionCertificates

namespace ExactPath.TipGap

/-- Exhaustive obstruction for every initial graceful labeling. -/
theorem labeling_obstructed (f : GracefulLabeling tenGraph 9) : Obstructed (coreOf f.label) := by
  have hm := actual_core_mem f
  simp only [representatives, lowerRepresentatives, representatives0, representatives1,
    representatives0_0, representatives0_1, representatives0_2, representatives0_3, representatives0_4, representatives0_5, representatives0_6, representatives0_7, representatives0_8, representatives0_9, representatives1_0, representatives1_1, representatives1_2, representatives1_3, representatives1_4, representatives1_5, representatives1_6, representatives1_7, representatives1_8, representatives1_9,
    List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] at hm
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47
  · rw [h0]; exact check0
  · rw [h1]; exact check1
  · rw [h2]; exact check2
  · rw [h3]; exact check3
  · rw [h4]; exact check4
  · rw [h5]; exact check5
  · rw [h6]; exact check6
  · rw [h7]; exact check7
  · rw [h8]; exact check8
  · rw [h9]; exact check9
  · rw [h10]; exact check10
  · rw [h11]; exact check11
  · rw [h12]; exact check12
  · rw [h13]; exact check13
  · rw [h14]; exact check14
  · rw [h15]; exact check15
  · rw [h16]; exact check16
  · rw [h17]; exact check17
  · rw [h18]; exact check18
  · rw [h19]; exact check19
  · rw [h20]; exact check20
  · rw [h21]; exact check21
  · rw [h22]; exact check22
  · rw [h23]; exact check23
  · rw [h24]; exact check24
  · rw [h25]; exact check25
  · rw [h26]; exact check26
  · rw [h27]; exact check27
  · rw [h28]; exact check28
  · rw [h29]; exact check29
  · rw [h30]; exact check30
  · rw [h31]; exact check31
  · rw [h32]; exact check32
  · rw [h33]; exact check33
  · rw [h34]; exact check34
  · rw [h35]; exact check35
  · rw [h36]; exact check36
  · rw [h37]; exact check37
  · rw [h38]; exact check38
  · rw [h39]; exact check39
  · rw [h40]; exact check40
  · rw [h41]; exact check41
  · rw [h42]; exact check42
  · rw [h43]; exact check43
  · rw [h44]; exact check44
  · rw [h45]; exact check45
  · rw [h46]; exact check46
  · rw [h47]; exact check47

end ExactPath.TipGap
