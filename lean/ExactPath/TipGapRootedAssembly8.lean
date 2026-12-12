import ExactPath.TipGapRootedShard8_0
import ExactPath.TipGapRootedShard8_1
import ExactPath.TipGapRootedShard8_2
import ExactPath.TipGapRootedShard8_3
import ExactPath.TipGapRootedShard8_4
import ExactPath.TipGapRootedShard8_5
import ExactPath.TipGapRootedShard8_6
import ExactPath.TipGapRootedShard8_7
import ExactPath.TipGapRootedShard8_8
import ExactPath.TipGapRootedShard8_9
import ExactPath.TipGapRootedShard8_10
import ExactPath.TipGapRootedShard8_11
import ExactPath.TipGapRootedShard8_12
import ExactPath.TipGapRootedShard8_13
import ExactPath.TipGapRootedShard8_14
import ExactPath.TipGapRootedShard8_15
import ExactPath.TipGapRootedShard8_16
import ExactPath.TipGapRootedShard8_17
import ExactPath.TipGapRootedShard8_18
import ExactPath.TipGapRootedShard8_19
import ExactPath.TipGapRootedShard8_20
import ExactPath.TipGapRootedShard8_21
import ExactPath.TipGapRootedShard8_22
import ExactPath.TipGapRootedShard8_23
import ExactPath.TipGapRootedShard8_24
import ExactPath.TipGapRootedShard8_25
import ExactPath.TipGapRootedShard8_26
import ExactPath.TipGapRootedShard8_27
import ExactPath.TipGapRootedShard8_28
import ExactPath.TipGapRootedHashData8

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGoodGroup8_0 (i : Fin 286) (hl : 0 ≤ i.val) (hu : i.val < 10) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_0
  · exact rootedGoodPoint8_1
  · exact rootedGoodPoint8_2
  · exact rootedGoodPoint8_3
  · exact rootedGoodPoint8_4
  · exact rootedGoodPoint8_5
  · exact rootedGoodPoint8_6
  · exact rootedGoodPoint8_7
  · exact rootedGoodPoint8_8
  · exact rootedGoodPoint8_9

theorem rootedMoveGroup8_0 (i : Fin 286) (hl : 0 ≤ i.val) (hu : i.val < 10) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_0
  · exact rootedMoveValid8_1
  · exact rootedMoveValid8_2
  · exact rootedMoveValid8_3
  · exact rootedMoveValid8_4
  · exact rootedMoveValid8_5
  · exact rootedMoveValid8_6
  · exact rootedMoveValid8_7
  · exact rootedMoveValid8_8
  · exact rootedMoveValid8_9

theorem rootedHashGroup8_0 (i : Fin 286) (hl : 0 ≤ i.val) (hu : i.val < 10) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_0
  · exact rootedHashPoint8_1
  · exact rootedHashPoint8_2
  · exact rootedHashPoint8_3
  · exact rootedHashPoint8_4
  · exact rootedHashPoint8_5
  · exact rootedHashPoint8_6
  · exact rootedHashPoint8_7
  · exact rootedHashPoint8_8
  · exact rootedHashPoint8_9

theorem rootedGoodGroup8_1 (i : Fin 286) (hl : 10 ≤ i.val) (hu : i.val < 20) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_10
  · exact rootedGoodPoint8_11
  · exact rootedGoodPoint8_12
  · exact rootedGoodPoint8_13
  · exact rootedGoodPoint8_14
  · exact rootedGoodPoint8_15
  · exact rootedGoodPoint8_16
  · exact rootedGoodPoint8_17
  · exact rootedGoodPoint8_18
  · exact rootedGoodPoint8_19

theorem rootedMoveGroup8_1 (i : Fin 286) (hl : 10 ≤ i.val) (hu : i.val < 20) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_10
  · exact rootedMoveValid8_11
  · exact rootedMoveValid8_12
  · exact rootedMoveValid8_13
  · exact rootedMoveValid8_14
  · exact rootedMoveValid8_15
  · exact rootedMoveValid8_16
  · exact rootedMoveValid8_17
  · exact rootedMoveValid8_18
  · exact rootedMoveValid8_19

theorem rootedHashGroup8_1 (i : Fin 286) (hl : 10 ≤ i.val) (hu : i.val < 20) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_10
  · exact rootedHashPoint8_11
  · exact rootedHashPoint8_12
  · exact rootedHashPoint8_13
  · exact rootedHashPoint8_14
  · exact rootedHashPoint8_15
  · exact rootedHashPoint8_16
  · exact rootedHashPoint8_17
  · exact rootedHashPoint8_18
  · exact rootedHashPoint8_19

theorem rootedGoodGroup8_2 (i : Fin 286) (hl : 20 ≤ i.val) (hu : i.val < 30) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_20
  · exact rootedGoodPoint8_21
  · exact rootedGoodPoint8_22
  · exact rootedGoodPoint8_23
  · exact rootedGoodPoint8_24
  · exact rootedGoodPoint8_25
  · exact rootedGoodPoint8_26
  · exact rootedGoodPoint8_27
  · exact rootedGoodPoint8_28
  · exact rootedGoodPoint8_29

theorem rootedMoveGroup8_2 (i : Fin 286) (hl : 20 ≤ i.val) (hu : i.val < 30) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_20
  · exact rootedMoveValid8_21
  · exact rootedMoveValid8_22
  · exact rootedMoveValid8_23
  · exact rootedMoveValid8_24
  · exact rootedMoveValid8_25
  · exact rootedMoveValid8_26
  · exact rootedMoveValid8_27
  · exact rootedMoveValid8_28
  · exact rootedMoveValid8_29

theorem rootedHashGroup8_2 (i : Fin 286) (hl : 20 ≤ i.val) (hu : i.val < 30) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_20
  · exact rootedHashPoint8_21
  · exact rootedHashPoint8_22
  · exact rootedHashPoint8_23
  · exact rootedHashPoint8_24
  · exact rootedHashPoint8_25
  · exact rootedHashPoint8_26
  · exact rootedHashPoint8_27
  · exact rootedHashPoint8_28
  · exact rootedHashPoint8_29

theorem rootedGoodGroup8_3 (i : Fin 286) (hl : 30 ≤ i.val) (hu : i.val < 40) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_30
  · exact rootedGoodPoint8_31
  · exact rootedGoodPoint8_32
  · exact rootedGoodPoint8_33
  · exact rootedGoodPoint8_34
  · exact rootedGoodPoint8_35
  · exact rootedGoodPoint8_36
  · exact rootedGoodPoint8_37
  · exact rootedGoodPoint8_38
  · exact rootedGoodPoint8_39

theorem rootedMoveGroup8_3 (i : Fin 286) (hl : 30 ≤ i.val) (hu : i.val < 40) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_30
  · exact rootedMoveValid8_31
  · exact rootedMoveValid8_32
  · exact rootedMoveValid8_33
  · exact rootedMoveValid8_34
  · exact rootedMoveValid8_35
  · exact rootedMoveValid8_36
  · exact rootedMoveValid8_37
  · exact rootedMoveValid8_38
  · exact rootedMoveValid8_39

theorem rootedHashGroup8_3 (i : Fin 286) (hl : 30 ≤ i.val) (hu : i.val < 40) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_30
  · exact rootedHashPoint8_31
  · exact rootedHashPoint8_32
  · exact rootedHashPoint8_33
  · exact rootedHashPoint8_34
  · exact rootedHashPoint8_35
  · exact rootedHashPoint8_36
  · exact rootedHashPoint8_37
  · exact rootedHashPoint8_38
  · exact rootedHashPoint8_39

theorem rootedGoodGroup8_4 (i : Fin 286) (hl : 40 ≤ i.val) (hu : i.val < 50) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_40
  · exact rootedGoodPoint8_41
  · exact rootedGoodPoint8_42
  · exact rootedGoodPoint8_43
  · exact rootedGoodPoint8_44
  · exact rootedGoodPoint8_45
  · exact rootedGoodPoint8_46
  · exact rootedGoodPoint8_47
  · exact rootedGoodPoint8_48
  · exact rootedGoodPoint8_49

theorem rootedMoveGroup8_4 (i : Fin 286) (hl : 40 ≤ i.val) (hu : i.val < 50) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_40
  · exact rootedMoveValid8_41
  · exact rootedMoveValid8_42
  · exact rootedMoveValid8_43
  · exact rootedMoveValid8_44
  · exact rootedMoveValid8_45
  · exact rootedMoveValid8_46
  · exact rootedMoveValid8_47
  · exact rootedMoveValid8_48
  · exact rootedMoveValid8_49

theorem rootedHashGroup8_4 (i : Fin 286) (hl : 40 ≤ i.val) (hu : i.val < 50) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_40
  · exact rootedHashPoint8_41
  · exact rootedHashPoint8_42
  · exact rootedHashPoint8_43
  · exact rootedHashPoint8_44
  · exact rootedHashPoint8_45
  · exact rootedHashPoint8_46
  · exact rootedHashPoint8_47
  · exact rootedHashPoint8_48
  · exact rootedHashPoint8_49

theorem rootedGoodGroup8_5 (i : Fin 286) (hl : 50 ≤ i.val) (hu : i.val < 60) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_50
  · exact rootedGoodPoint8_51
  · exact rootedGoodPoint8_52
  · exact rootedGoodPoint8_53
  · exact rootedGoodPoint8_54
  · exact rootedGoodPoint8_55
  · exact rootedGoodPoint8_56
  · exact rootedGoodPoint8_57
  · exact rootedGoodPoint8_58
  · exact rootedGoodPoint8_59

theorem rootedMoveGroup8_5 (i : Fin 286) (hl : 50 ≤ i.val) (hu : i.val < 60) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_50
  · exact rootedMoveValid8_51
  · exact rootedMoveValid8_52
  · exact rootedMoveValid8_53
  · exact rootedMoveValid8_54
  · exact rootedMoveValid8_55
  · exact rootedMoveValid8_56
  · exact rootedMoveValid8_57
  · exact rootedMoveValid8_58
  · exact rootedMoveValid8_59

theorem rootedHashGroup8_5 (i : Fin 286) (hl : 50 ≤ i.val) (hu : i.val < 60) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_50
  · exact rootedHashPoint8_51
  · exact rootedHashPoint8_52
  · exact rootedHashPoint8_53
  · exact rootedHashPoint8_54
  · exact rootedHashPoint8_55
  · exact rootedHashPoint8_56
  · exact rootedHashPoint8_57
  · exact rootedHashPoint8_58
  · exact rootedHashPoint8_59

theorem rootedGoodGroup8_6 (i : Fin 286) (hl : 60 ≤ i.val) (hu : i.val < 70) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_60
  · exact rootedGoodPoint8_61
  · exact rootedGoodPoint8_62
  · exact rootedGoodPoint8_63
  · exact rootedGoodPoint8_64
  · exact rootedGoodPoint8_65
  · exact rootedGoodPoint8_66
  · exact rootedGoodPoint8_67
  · exact rootedGoodPoint8_68
  · exact rootedGoodPoint8_69

theorem rootedMoveGroup8_6 (i : Fin 286) (hl : 60 ≤ i.val) (hu : i.val < 70) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_60
  · exact rootedMoveValid8_61
  · exact rootedMoveValid8_62
  · exact rootedMoveValid8_63
  · exact rootedMoveValid8_64
  · exact rootedMoveValid8_65
  · exact rootedMoveValid8_66
  · exact rootedMoveValid8_67
  · exact rootedMoveValid8_68
  · exact rootedMoveValid8_69

theorem rootedHashGroup8_6 (i : Fin 286) (hl : 60 ≤ i.val) (hu : i.val < 70) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_60
  · exact rootedHashPoint8_61
  · exact rootedHashPoint8_62
  · exact rootedHashPoint8_63
  · exact rootedHashPoint8_64
  · exact rootedHashPoint8_65
  · exact rootedHashPoint8_66
  · exact rootedHashPoint8_67
  · exact rootedHashPoint8_68
  · exact rootedHashPoint8_69

theorem rootedGoodGroup8_7 (i : Fin 286) (hl : 70 ≤ i.val) (hu : i.val < 80) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_70
  · exact rootedGoodPoint8_71
  · exact rootedGoodPoint8_72
  · exact rootedGoodPoint8_73
  · exact rootedGoodPoint8_74
  · exact rootedGoodPoint8_75
  · exact rootedGoodPoint8_76
  · exact rootedGoodPoint8_77
  · exact rootedGoodPoint8_78
  · exact rootedGoodPoint8_79

theorem rootedMoveGroup8_7 (i : Fin 286) (hl : 70 ≤ i.val) (hu : i.val < 80) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_70
  · exact rootedMoveValid8_71
  · exact rootedMoveValid8_72
  · exact rootedMoveValid8_73
  · exact rootedMoveValid8_74
  · exact rootedMoveValid8_75
  · exact rootedMoveValid8_76
  · exact rootedMoveValid8_77
  · exact rootedMoveValid8_78
  · exact rootedMoveValid8_79

theorem rootedHashGroup8_7 (i : Fin 286) (hl : 70 ≤ i.val) (hu : i.val < 80) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_70
  · exact rootedHashPoint8_71
  · exact rootedHashPoint8_72
  · exact rootedHashPoint8_73
  · exact rootedHashPoint8_74
  · exact rootedHashPoint8_75
  · exact rootedHashPoint8_76
  · exact rootedHashPoint8_77
  · exact rootedHashPoint8_78
  · exact rootedHashPoint8_79

theorem rootedGoodGroup8_8 (i : Fin 286) (hl : 80 ≤ i.val) (hu : i.val < 90) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_80
  · exact rootedGoodPoint8_81
  · exact rootedGoodPoint8_82
  · exact rootedGoodPoint8_83
  · exact rootedGoodPoint8_84
  · exact rootedGoodPoint8_85
  · exact rootedGoodPoint8_86
  · exact rootedGoodPoint8_87
  · exact rootedGoodPoint8_88
  · exact rootedGoodPoint8_89

theorem rootedMoveGroup8_8 (i : Fin 286) (hl : 80 ≤ i.val) (hu : i.val < 90) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_80
  · exact rootedMoveValid8_81
  · exact rootedMoveValid8_82
  · exact rootedMoveValid8_83
  · exact rootedMoveValid8_84
  · exact rootedMoveValid8_85
  · exact rootedMoveValid8_86
  · exact rootedMoveValid8_87
  · exact rootedMoveValid8_88
  · exact rootedMoveValid8_89

theorem rootedHashGroup8_8 (i : Fin 286) (hl : 80 ≤ i.val) (hu : i.val < 90) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_80
  · exact rootedHashPoint8_81
  · exact rootedHashPoint8_82
  · exact rootedHashPoint8_83
  · exact rootedHashPoint8_84
  · exact rootedHashPoint8_85
  · exact rootedHashPoint8_86
  · exact rootedHashPoint8_87
  · exact rootedHashPoint8_88
  · exact rootedHashPoint8_89

theorem rootedGoodGroup8_9 (i : Fin 286) (hl : 90 ≤ i.val) (hu : i.val < 100) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_90
  · exact rootedGoodPoint8_91
  · exact rootedGoodPoint8_92
  · exact rootedGoodPoint8_93
  · exact rootedGoodPoint8_94
  · exact rootedGoodPoint8_95
  · exact rootedGoodPoint8_96
  · exact rootedGoodPoint8_97
  · exact rootedGoodPoint8_98
  · exact rootedGoodPoint8_99

theorem rootedMoveGroup8_9 (i : Fin 286) (hl : 90 ≤ i.val) (hu : i.val < 100) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_90
  · exact rootedMoveValid8_91
  · exact rootedMoveValid8_92
  · exact rootedMoveValid8_93
  · exact rootedMoveValid8_94
  · exact rootedMoveValid8_95
  · exact rootedMoveValid8_96
  · exact rootedMoveValid8_97
  · exact rootedMoveValid8_98
  · exact rootedMoveValid8_99

theorem rootedHashGroup8_9 (i : Fin 286) (hl : 90 ≤ i.val) (hu : i.val < 100) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_90
  · exact rootedHashPoint8_91
  · exact rootedHashPoint8_92
  · exact rootedHashPoint8_93
  · exact rootedHashPoint8_94
  · exact rootedHashPoint8_95
  · exact rootedHashPoint8_96
  · exact rootedHashPoint8_97
  · exact rootedHashPoint8_98
  · exact rootedHashPoint8_99

theorem rootedGoodGroup8_10 (i : Fin 286) (hl : 100 ≤ i.val) (hu : i.val < 110) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_100
  · exact rootedGoodPoint8_101
  · exact rootedGoodPoint8_102
  · exact rootedGoodPoint8_103
  · exact rootedGoodPoint8_104
  · exact rootedGoodPoint8_105
  · exact rootedGoodPoint8_106
  · exact rootedGoodPoint8_107
  · exact rootedGoodPoint8_108
  · exact rootedGoodPoint8_109

theorem rootedMoveGroup8_10 (i : Fin 286) (hl : 100 ≤ i.val) (hu : i.val < 110) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_100
  · exact rootedMoveValid8_101
  · exact rootedMoveValid8_102
  · exact rootedMoveValid8_103
  · exact rootedMoveValid8_104
  · exact rootedMoveValid8_105
  · exact rootedMoveValid8_106
  · exact rootedMoveValid8_107
  · exact rootedMoveValid8_108
  · exact rootedMoveValid8_109

theorem rootedHashGroup8_10 (i : Fin 286) (hl : 100 ≤ i.val) (hu : i.val < 110) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_100
  · exact rootedHashPoint8_101
  · exact rootedHashPoint8_102
  · exact rootedHashPoint8_103
  · exact rootedHashPoint8_104
  · exact rootedHashPoint8_105
  · exact rootedHashPoint8_106
  · exact rootedHashPoint8_107
  · exact rootedHashPoint8_108
  · exact rootedHashPoint8_109

theorem rootedGoodGroup8_11 (i : Fin 286) (hl : 110 ≤ i.val) (hu : i.val < 120) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_110
  · exact rootedGoodPoint8_111
  · exact rootedGoodPoint8_112
  · exact rootedGoodPoint8_113
  · exact rootedGoodPoint8_114
  · exact rootedGoodPoint8_115
  · exact rootedGoodPoint8_116
  · exact rootedGoodPoint8_117
  · exact rootedGoodPoint8_118
  · exact rootedGoodPoint8_119

theorem rootedMoveGroup8_11 (i : Fin 286) (hl : 110 ≤ i.val) (hu : i.val < 120) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_110
  · exact rootedMoveValid8_111
  · exact rootedMoveValid8_112
  · exact rootedMoveValid8_113
  · exact rootedMoveValid8_114
  · exact rootedMoveValid8_115
  · exact rootedMoveValid8_116
  · exact rootedMoveValid8_117
  · exact rootedMoveValid8_118
  · exact rootedMoveValid8_119

theorem rootedHashGroup8_11 (i : Fin 286) (hl : 110 ≤ i.val) (hu : i.val < 120) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_110
  · exact rootedHashPoint8_111
  · exact rootedHashPoint8_112
  · exact rootedHashPoint8_113
  · exact rootedHashPoint8_114
  · exact rootedHashPoint8_115
  · exact rootedHashPoint8_116
  · exact rootedHashPoint8_117
  · exact rootedHashPoint8_118
  · exact rootedHashPoint8_119

theorem rootedGoodGroup8_12 (i : Fin 286) (hl : 120 ≤ i.val) (hu : i.val < 130) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_120
  · exact rootedGoodPoint8_121
  · exact rootedGoodPoint8_122
  · exact rootedGoodPoint8_123
  · exact rootedGoodPoint8_124
  · exact rootedGoodPoint8_125
  · exact rootedGoodPoint8_126
  · exact rootedGoodPoint8_127
  · exact rootedGoodPoint8_128
  · exact rootedGoodPoint8_129

theorem rootedMoveGroup8_12 (i : Fin 286) (hl : 120 ≤ i.val) (hu : i.val < 130) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_120
  · exact rootedMoveValid8_121
  · exact rootedMoveValid8_122
  · exact rootedMoveValid8_123
  · exact rootedMoveValid8_124
  · exact rootedMoveValid8_125
  · exact rootedMoveValid8_126
  · exact rootedMoveValid8_127
  · exact rootedMoveValid8_128
  · exact rootedMoveValid8_129

theorem rootedHashGroup8_12 (i : Fin 286) (hl : 120 ≤ i.val) (hu : i.val < 130) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_120
  · exact rootedHashPoint8_121
  · exact rootedHashPoint8_122
  · exact rootedHashPoint8_123
  · exact rootedHashPoint8_124
  · exact rootedHashPoint8_125
  · exact rootedHashPoint8_126
  · exact rootedHashPoint8_127
  · exact rootedHashPoint8_128
  · exact rootedHashPoint8_129

theorem rootedGoodGroup8_13 (i : Fin 286) (hl : 130 ≤ i.val) (hu : i.val < 140) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_130
  · exact rootedGoodPoint8_131
  · exact rootedGoodPoint8_132
  · exact rootedGoodPoint8_133
  · exact rootedGoodPoint8_134
  · exact rootedGoodPoint8_135
  · exact rootedGoodPoint8_136
  · exact rootedGoodPoint8_137
  · exact rootedGoodPoint8_138
  · exact rootedGoodPoint8_139

theorem rootedMoveGroup8_13 (i : Fin 286) (hl : 130 ≤ i.val) (hu : i.val < 140) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_130
  · exact rootedMoveValid8_131
  · exact rootedMoveValid8_132
  · exact rootedMoveValid8_133
  · exact rootedMoveValid8_134
  · exact rootedMoveValid8_135
  · exact rootedMoveValid8_136
  · exact rootedMoveValid8_137
  · exact rootedMoveValid8_138
  · exact rootedMoveValid8_139

theorem rootedHashGroup8_13 (i : Fin 286) (hl : 130 ≤ i.val) (hu : i.val < 140) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_130
  · exact rootedHashPoint8_131
  · exact rootedHashPoint8_132
  · exact rootedHashPoint8_133
  · exact rootedHashPoint8_134
  · exact rootedHashPoint8_135
  · exact rootedHashPoint8_136
  · exact rootedHashPoint8_137
  · exact rootedHashPoint8_138
  · exact rootedHashPoint8_139

theorem rootedGoodGroup8_14 (i : Fin 286) (hl : 140 ≤ i.val) (hu : i.val < 150) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_140
  · exact rootedGoodPoint8_141
  · exact rootedGoodPoint8_142
  · exact rootedGoodPoint8_143
  · exact rootedGoodPoint8_144
  · exact rootedGoodPoint8_145
  · exact rootedGoodPoint8_146
  · exact rootedGoodPoint8_147
  · exact rootedGoodPoint8_148
  · exact rootedGoodPoint8_149

theorem rootedMoveGroup8_14 (i : Fin 286) (hl : 140 ≤ i.val) (hu : i.val < 150) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_140
  · exact rootedMoveValid8_141
  · exact rootedMoveValid8_142
  · exact rootedMoveValid8_143
  · exact rootedMoveValid8_144
  · exact rootedMoveValid8_145
  · exact rootedMoveValid8_146
  · exact rootedMoveValid8_147
  · exact rootedMoveValid8_148
  · exact rootedMoveValid8_149

theorem rootedHashGroup8_14 (i : Fin 286) (hl : 140 ≤ i.val) (hu : i.val < 150) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_140
  · exact rootedHashPoint8_141
  · exact rootedHashPoint8_142
  · exact rootedHashPoint8_143
  · exact rootedHashPoint8_144
  · exact rootedHashPoint8_145
  · exact rootedHashPoint8_146
  · exact rootedHashPoint8_147
  · exact rootedHashPoint8_148
  · exact rootedHashPoint8_149

theorem rootedGoodGroup8_15 (i : Fin 286) (hl : 150 ≤ i.val) (hu : i.val < 160) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_150
  · exact rootedGoodPoint8_151
  · exact rootedGoodPoint8_152
  · exact rootedGoodPoint8_153
  · exact rootedGoodPoint8_154
  · exact rootedGoodPoint8_155
  · exact rootedGoodPoint8_156
  · exact rootedGoodPoint8_157
  · exact rootedGoodPoint8_158
  · exact rootedGoodPoint8_159

theorem rootedMoveGroup8_15 (i : Fin 286) (hl : 150 ≤ i.val) (hu : i.val < 160) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_150
  · exact rootedMoveValid8_151
  · exact rootedMoveValid8_152
  · exact rootedMoveValid8_153
  · exact rootedMoveValid8_154
  · exact rootedMoveValid8_155
  · exact rootedMoveValid8_156
  · exact rootedMoveValid8_157
  · exact rootedMoveValid8_158
  · exact rootedMoveValid8_159

theorem rootedHashGroup8_15 (i : Fin 286) (hl : 150 ≤ i.val) (hu : i.val < 160) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_150
  · exact rootedHashPoint8_151
  · exact rootedHashPoint8_152
  · exact rootedHashPoint8_153
  · exact rootedHashPoint8_154
  · exact rootedHashPoint8_155
  · exact rootedHashPoint8_156
  · exact rootedHashPoint8_157
  · exact rootedHashPoint8_158
  · exact rootedHashPoint8_159

theorem rootedGoodGroup8_16 (i : Fin 286) (hl : 160 ≤ i.val) (hu : i.val < 170) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_160
  · exact rootedGoodPoint8_161
  · exact rootedGoodPoint8_162
  · exact rootedGoodPoint8_163
  · exact rootedGoodPoint8_164
  · exact rootedGoodPoint8_165
  · exact rootedGoodPoint8_166
  · exact rootedGoodPoint8_167
  · exact rootedGoodPoint8_168
  · exact rootedGoodPoint8_169

theorem rootedMoveGroup8_16 (i : Fin 286) (hl : 160 ≤ i.val) (hu : i.val < 170) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_160
  · exact rootedMoveValid8_161
  · exact rootedMoveValid8_162
  · exact rootedMoveValid8_163
  · exact rootedMoveValid8_164
  · exact rootedMoveValid8_165
  · exact rootedMoveValid8_166
  · exact rootedMoveValid8_167
  · exact rootedMoveValid8_168
  · exact rootedMoveValid8_169

theorem rootedHashGroup8_16 (i : Fin 286) (hl : 160 ≤ i.val) (hu : i.val < 170) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_160
  · exact rootedHashPoint8_161
  · exact rootedHashPoint8_162
  · exact rootedHashPoint8_163
  · exact rootedHashPoint8_164
  · exact rootedHashPoint8_165
  · exact rootedHashPoint8_166
  · exact rootedHashPoint8_167
  · exact rootedHashPoint8_168
  · exact rootedHashPoint8_169

theorem rootedGoodGroup8_17 (i : Fin 286) (hl : 170 ≤ i.val) (hu : i.val < 180) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_170
  · exact rootedGoodPoint8_171
  · exact rootedGoodPoint8_172
  · exact rootedGoodPoint8_173
  · exact rootedGoodPoint8_174
  · exact rootedGoodPoint8_175
  · exact rootedGoodPoint8_176
  · exact rootedGoodPoint8_177
  · exact rootedGoodPoint8_178
  · exact rootedGoodPoint8_179

theorem rootedMoveGroup8_17 (i : Fin 286) (hl : 170 ≤ i.val) (hu : i.val < 180) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_170
  · exact rootedMoveValid8_171
  · exact rootedMoveValid8_172
  · exact rootedMoveValid8_173
  · exact rootedMoveValid8_174
  · exact rootedMoveValid8_175
  · exact rootedMoveValid8_176
  · exact rootedMoveValid8_177
  · exact rootedMoveValid8_178
  · exact rootedMoveValid8_179

theorem rootedHashGroup8_17 (i : Fin 286) (hl : 170 ≤ i.val) (hu : i.val < 180) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_170
  · exact rootedHashPoint8_171
  · exact rootedHashPoint8_172
  · exact rootedHashPoint8_173
  · exact rootedHashPoint8_174
  · exact rootedHashPoint8_175
  · exact rootedHashPoint8_176
  · exact rootedHashPoint8_177
  · exact rootedHashPoint8_178
  · exact rootedHashPoint8_179

theorem rootedGoodGroup8_18 (i : Fin 286) (hl : 180 ≤ i.val) (hu : i.val < 190) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_180
  · exact rootedGoodPoint8_181
  · exact rootedGoodPoint8_182
  · exact rootedGoodPoint8_183
  · exact rootedGoodPoint8_184
  · exact rootedGoodPoint8_185
  · exact rootedGoodPoint8_186
  · exact rootedGoodPoint8_187
  · exact rootedGoodPoint8_188
  · exact rootedGoodPoint8_189

theorem rootedMoveGroup8_18 (i : Fin 286) (hl : 180 ≤ i.val) (hu : i.val < 190) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_180
  · exact rootedMoveValid8_181
  · exact rootedMoveValid8_182
  · exact rootedMoveValid8_183
  · exact rootedMoveValid8_184
  · exact rootedMoveValid8_185
  · exact rootedMoveValid8_186
  · exact rootedMoveValid8_187
  · exact rootedMoveValid8_188
  · exact rootedMoveValid8_189

theorem rootedHashGroup8_18 (i : Fin 286) (hl : 180 ≤ i.val) (hu : i.val < 190) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_180
  · exact rootedHashPoint8_181
  · exact rootedHashPoint8_182
  · exact rootedHashPoint8_183
  · exact rootedHashPoint8_184
  · exact rootedHashPoint8_185
  · exact rootedHashPoint8_186
  · exact rootedHashPoint8_187
  · exact rootedHashPoint8_188
  · exact rootedHashPoint8_189

theorem rootedGoodGroup8_19 (i : Fin 286) (hl : 190 ≤ i.val) (hu : i.val < 200) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_190
  · exact rootedGoodPoint8_191
  · exact rootedGoodPoint8_192
  · exact rootedGoodPoint8_193
  · exact rootedGoodPoint8_194
  · exact rootedGoodPoint8_195
  · exact rootedGoodPoint8_196
  · exact rootedGoodPoint8_197
  · exact rootedGoodPoint8_198
  · exact rootedGoodPoint8_199

theorem rootedMoveGroup8_19 (i : Fin 286) (hl : 190 ≤ i.val) (hu : i.val < 200) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_190
  · exact rootedMoveValid8_191
  · exact rootedMoveValid8_192
  · exact rootedMoveValid8_193
  · exact rootedMoveValid8_194
  · exact rootedMoveValid8_195
  · exact rootedMoveValid8_196
  · exact rootedMoveValid8_197
  · exact rootedMoveValid8_198
  · exact rootedMoveValid8_199

theorem rootedHashGroup8_19 (i : Fin 286) (hl : 190 ≤ i.val) (hu : i.val < 200) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_190
  · exact rootedHashPoint8_191
  · exact rootedHashPoint8_192
  · exact rootedHashPoint8_193
  · exact rootedHashPoint8_194
  · exact rootedHashPoint8_195
  · exact rootedHashPoint8_196
  · exact rootedHashPoint8_197
  · exact rootedHashPoint8_198
  · exact rootedHashPoint8_199

theorem rootedGoodGroup8_20 (i : Fin 286) (hl : 200 ≤ i.val) (hu : i.val < 210) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_200
  · exact rootedGoodPoint8_201
  · exact rootedGoodPoint8_202
  · exact rootedGoodPoint8_203
  · exact rootedGoodPoint8_204
  · exact rootedGoodPoint8_205
  · exact rootedGoodPoint8_206
  · exact rootedGoodPoint8_207
  · exact rootedGoodPoint8_208
  · exact rootedGoodPoint8_209

theorem rootedMoveGroup8_20 (i : Fin 286) (hl : 200 ≤ i.val) (hu : i.val < 210) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_200
  · exact rootedMoveValid8_201
  · exact rootedMoveValid8_202
  · exact rootedMoveValid8_203
  · exact rootedMoveValid8_204
  · exact rootedMoveValid8_205
  · exact rootedMoveValid8_206
  · exact rootedMoveValid8_207
  · exact rootedMoveValid8_208
  · exact rootedMoveValid8_209

theorem rootedHashGroup8_20 (i : Fin 286) (hl : 200 ≤ i.val) (hu : i.val < 210) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_200
  · exact rootedHashPoint8_201
  · exact rootedHashPoint8_202
  · exact rootedHashPoint8_203
  · exact rootedHashPoint8_204
  · exact rootedHashPoint8_205
  · exact rootedHashPoint8_206
  · exact rootedHashPoint8_207
  · exact rootedHashPoint8_208
  · exact rootedHashPoint8_209

theorem rootedGoodGroup8_21 (i : Fin 286) (hl : 210 ≤ i.val) (hu : i.val < 220) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_210
  · exact rootedGoodPoint8_211
  · exact rootedGoodPoint8_212
  · exact rootedGoodPoint8_213
  · exact rootedGoodPoint8_214
  · exact rootedGoodPoint8_215
  · exact rootedGoodPoint8_216
  · exact rootedGoodPoint8_217
  · exact rootedGoodPoint8_218
  · exact rootedGoodPoint8_219

theorem rootedMoveGroup8_21 (i : Fin 286) (hl : 210 ≤ i.val) (hu : i.val < 220) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_210
  · exact rootedMoveValid8_211
  · exact rootedMoveValid8_212
  · exact rootedMoveValid8_213
  · exact rootedMoveValid8_214
  · exact rootedMoveValid8_215
  · exact rootedMoveValid8_216
  · exact rootedMoveValid8_217
  · exact rootedMoveValid8_218
  · exact rootedMoveValid8_219

theorem rootedHashGroup8_21 (i : Fin 286) (hl : 210 ≤ i.val) (hu : i.val < 220) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_210
  · exact rootedHashPoint8_211
  · exact rootedHashPoint8_212
  · exact rootedHashPoint8_213
  · exact rootedHashPoint8_214
  · exact rootedHashPoint8_215
  · exact rootedHashPoint8_216
  · exact rootedHashPoint8_217
  · exact rootedHashPoint8_218
  · exact rootedHashPoint8_219

theorem rootedGoodGroup8_22 (i : Fin 286) (hl : 220 ≤ i.val) (hu : i.val < 230) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_220
  · exact rootedGoodPoint8_221
  · exact rootedGoodPoint8_222
  · exact rootedGoodPoint8_223
  · exact rootedGoodPoint8_224
  · exact rootedGoodPoint8_225
  · exact rootedGoodPoint8_226
  · exact rootedGoodPoint8_227
  · exact rootedGoodPoint8_228
  · exact rootedGoodPoint8_229

theorem rootedMoveGroup8_22 (i : Fin 286) (hl : 220 ≤ i.val) (hu : i.val < 230) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_220
  · exact rootedMoveValid8_221
  · exact rootedMoveValid8_222
  · exact rootedMoveValid8_223
  · exact rootedMoveValid8_224
  · exact rootedMoveValid8_225
  · exact rootedMoveValid8_226
  · exact rootedMoveValid8_227
  · exact rootedMoveValid8_228
  · exact rootedMoveValid8_229

theorem rootedHashGroup8_22 (i : Fin 286) (hl : 220 ≤ i.val) (hu : i.val < 230) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_220
  · exact rootedHashPoint8_221
  · exact rootedHashPoint8_222
  · exact rootedHashPoint8_223
  · exact rootedHashPoint8_224
  · exact rootedHashPoint8_225
  · exact rootedHashPoint8_226
  · exact rootedHashPoint8_227
  · exact rootedHashPoint8_228
  · exact rootedHashPoint8_229

theorem rootedGoodGroup8_23 (i : Fin 286) (hl : 230 ≤ i.val) (hu : i.val < 240) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_230
  · exact rootedGoodPoint8_231
  · exact rootedGoodPoint8_232
  · exact rootedGoodPoint8_233
  · exact rootedGoodPoint8_234
  · exact rootedGoodPoint8_235
  · exact rootedGoodPoint8_236
  · exact rootedGoodPoint8_237
  · exact rootedGoodPoint8_238
  · exact rootedGoodPoint8_239

theorem rootedMoveGroup8_23 (i : Fin 286) (hl : 230 ≤ i.val) (hu : i.val < 240) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_230
  · exact rootedMoveValid8_231
  · exact rootedMoveValid8_232
  · exact rootedMoveValid8_233
  · exact rootedMoveValid8_234
  · exact rootedMoveValid8_235
  · exact rootedMoveValid8_236
  · exact rootedMoveValid8_237
  · exact rootedMoveValid8_238
  · exact rootedMoveValid8_239

theorem rootedHashGroup8_23 (i : Fin 286) (hl : 230 ≤ i.val) (hu : i.val < 240) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_230
  · exact rootedHashPoint8_231
  · exact rootedHashPoint8_232
  · exact rootedHashPoint8_233
  · exact rootedHashPoint8_234
  · exact rootedHashPoint8_235
  · exact rootedHashPoint8_236
  · exact rootedHashPoint8_237
  · exact rootedHashPoint8_238
  · exact rootedHashPoint8_239

theorem rootedGoodGroup8_24 (i : Fin 286) (hl : 240 ≤ i.val) (hu : i.val < 250) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_240
  · exact rootedGoodPoint8_241
  · exact rootedGoodPoint8_242
  · exact rootedGoodPoint8_243
  · exact rootedGoodPoint8_244
  · exact rootedGoodPoint8_245
  · exact rootedGoodPoint8_246
  · exact rootedGoodPoint8_247
  · exact rootedGoodPoint8_248
  · exact rootedGoodPoint8_249

theorem rootedMoveGroup8_24 (i : Fin 286) (hl : 240 ≤ i.val) (hu : i.val < 250) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_240
  · exact rootedMoveValid8_241
  · exact rootedMoveValid8_242
  · exact rootedMoveValid8_243
  · exact rootedMoveValid8_244
  · exact rootedMoveValid8_245
  · exact rootedMoveValid8_246
  · exact rootedMoveValid8_247
  · exact rootedMoveValid8_248
  · exact rootedMoveValid8_249

theorem rootedHashGroup8_24 (i : Fin 286) (hl : 240 ≤ i.val) (hu : i.val < 250) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_240
  · exact rootedHashPoint8_241
  · exact rootedHashPoint8_242
  · exact rootedHashPoint8_243
  · exact rootedHashPoint8_244
  · exact rootedHashPoint8_245
  · exact rootedHashPoint8_246
  · exact rootedHashPoint8_247
  · exact rootedHashPoint8_248
  · exact rootedHashPoint8_249

theorem rootedGoodGroup8_25 (i : Fin 286) (hl : 250 ≤ i.val) (hu : i.val < 260) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_250
  · exact rootedGoodPoint8_251
  · exact rootedGoodPoint8_252
  · exact rootedGoodPoint8_253
  · exact rootedGoodPoint8_254
  · exact rootedGoodPoint8_255
  · exact rootedGoodPoint8_256
  · exact rootedGoodPoint8_257
  · exact rootedGoodPoint8_258
  · exact rootedGoodPoint8_259

theorem rootedMoveGroup8_25 (i : Fin 286) (hl : 250 ≤ i.val) (hu : i.val < 260) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_250
  · exact rootedMoveValid8_251
  · exact rootedMoveValid8_252
  · exact rootedMoveValid8_253
  · exact rootedMoveValid8_254
  · exact rootedMoveValid8_255
  · exact rootedMoveValid8_256
  · exact rootedMoveValid8_257
  · exact rootedMoveValid8_258
  · exact rootedMoveValid8_259

theorem rootedHashGroup8_25 (i : Fin 286) (hl : 250 ≤ i.val) (hu : i.val < 260) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_250
  · exact rootedHashPoint8_251
  · exact rootedHashPoint8_252
  · exact rootedHashPoint8_253
  · exact rootedHashPoint8_254
  · exact rootedHashPoint8_255
  · exact rootedHashPoint8_256
  · exact rootedHashPoint8_257
  · exact rootedHashPoint8_258
  · exact rootedHashPoint8_259

theorem rootedGoodGroup8_26 (i : Fin 286) (hl : 260 ≤ i.val) (hu : i.val < 270) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_260
  · exact rootedGoodPoint8_261
  · exact rootedGoodPoint8_262
  · exact rootedGoodPoint8_263
  · exact rootedGoodPoint8_264
  · exact rootedGoodPoint8_265
  · exact rootedGoodPoint8_266
  · exact rootedGoodPoint8_267
  · exact rootedGoodPoint8_268
  · exact rootedGoodPoint8_269

theorem rootedMoveGroup8_26 (i : Fin 286) (hl : 260 ≤ i.val) (hu : i.val < 270) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_260
  · exact rootedMoveValid8_261
  · exact rootedMoveValid8_262
  · exact rootedMoveValid8_263
  · exact rootedMoveValid8_264
  · exact rootedMoveValid8_265
  · exact rootedMoveValid8_266
  · exact rootedMoveValid8_267
  · exact rootedMoveValid8_268
  · exact rootedMoveValid8_269

theorem rootedHashGroup8_26 (i : Fin 286) (hl : 260 ≤ i.val) (hu : i.val < 270) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_260
  · exact rootedHashPoint8_261
  · exact rootedHashPoint8_262
  · exact rootedHashPoint8_263
  · exact rootedHashPoint8_264
  · exact rootedHashPoint8_265
  · exact rootedHashPoint8_266
  · exact rootedHashPoint8_267
  · exact rootedHashPoint8_268
  · exact rootedHashPoint8_269

theorem rootedGoodGroup8_27 (i : Fin 286) (hl : 270 ≤ i.val) (hu : i.val < 280) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_270
  · exact rootedGoodPoint8_271
  · exact rootedGoodPoint8_272
  · exact rootedGoodPoint8_273
  · exact rootedGoodPoint8_274
  · exact rootedGoodPoint8_275
  · exact rootedGoodPoint8_276
  · exact rootedGoodPoint8_277
  · exact rootedGoodPoint8_278
  · exact rootedGoodPoint8_279

theorem rootedMoveGroup8_27 (i : Fin 286) (hl : 270 ≤ i.val) (hu : i.val < 280) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_270
  · exact rootedMoveValid8_271
  · exact rootedMoveValid8_272
  · exact rootedMoveValid8_273
  · exact rootedMoveValid8_274
  · exact rootedMoveValid8_275
  · exact rootedMoveValid8_276
  · exact rootedMoveValid8_277
  · exact rootedMoveValid8_278
  · exact rootedMoveValid8_279

theorem rootedHashGroup8_27 (i : Fin 286) (hl : 270 ≤ i.val) (hu : i.val < 280) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_270
  · exact rootedHashPoint8_271
  · exact rootedHashPoint8_272
  · exact rootedHashPoint8_273
  · exact rootedHashPoint8_274
  · exact rootedHashPoint8_275
  · exact rootedHashPoint8_276
  · exact rootedHashPoint8_277
  · exact rootedHashPoint8_278
  · exact rootedHashPoint8_279

theorem rootedGoodGroup8_28 (i : Fin 286) (hl : 280 ≤ i.val) (hu : i.val < 286) :
    GoodParent (rootedCodes8 i) := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedGoodPoint8_280
  · exact rootedGoodPoint8_281
  · exact rootedGoodPoint8_282
  · exact rootedGoodPoint8_283
  · exact rootedGoodPoint8_284
  · exact rootedGoodPoint8_285

theorem rootedMoveGroup8_28 (i : Fin 286) (hl : 280 ≤ i.val) (hu : i.val < 286) :
    (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedMoveValid8_280
  · exact rootedMoveValid8_281
  · exact rootedMoveValid8_282
  · exact rootedMoveValid8_283
  · exact rootedMoveValid8_284
  · exact rootedMoveValid8_285

theorem rootedHashGroup8_28 (i : Fin 286) (hl : 280 ≤ i.val) (hu : i.val < 286) :
    rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  rcases i with ⟨i,hi⟩
  interval_cases i
  · exact rootedHashPoint8_280
  · exact rootedHashPoint8_281
  · exact rootedHashPoint8_282
  · exact rootedHashPoint8_283
  · exact rootedHashPoint8_284
  · exact rootedHashPoint8_285

theorem rootedGoodAll8 : ∀ i : Fin 286, GoodParent (rootedCodes8 i) := by
  intro i
  have hb : i.val/10<29 := by have := i.isLt; omega
  interval_cases hq : i.val/10
  · exact rootedGoodGroup8_0 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_1 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_2 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_3 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_4 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_5 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_6 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_7 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_8 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_9 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_10 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_11 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_12 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_13 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_14 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_15 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_16 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_17 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_18 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_19 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_20 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_21 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_22 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_23 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_24 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_25 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_26 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_27 i (by omega) (by have := i.isLt; omega)
  · exact rootedGoodGroup8_28 i (by omega) (by have := i.isLt; omega)

theorem rootedMoveAll8 : ∀ i : Fin 286, (rootedMoves8 i).Valid (rootedCodes8 i) 0 := by
  intro i
  have hb : i.val/10<29 := by have := i.isLt; omega
  interval_cases hq : i.val/10
  · exact rootedMoveGroup8_0 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_1 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_2 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_3 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_4 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_5 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_6 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_7 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_8 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_9 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_10 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_11 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_12 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_13 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_14 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_15 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_16 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_17 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_18 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_19 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_20 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_21 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_22 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_23 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_24 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_25 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_26 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_27 i (by omega) (by have := i.isLt; omega)
  · exact rootedMoveGroup8_28 i (by omega) (by have := i.isLt; omega)

theorem rootedHashAll8 : ∀ i : Fin 286, rootedHash (rootedCodes8 i)=rootedHashValueFn8 i := by
  intro i
  have hb : i.val/10<29 := by have := i.isLt; omega
  interval_cases hq : i.val/10
  · exact rootedHashGroup8_0 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_1 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_2 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_3 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_4 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_5 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_6 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_7 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_8 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_9 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_10 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_11 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_12 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_13 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_14 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_15 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_16 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_17 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_18 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_19 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_20 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_21 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_22 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_23 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_24 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_25 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_26 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_27 i (by omega) (by have := i.isLt; omega)
  · exact rootedHashGroup8_28 i (by omega) (by have := i.isLt; omega)

end ExactPath.TipGap.Finite
