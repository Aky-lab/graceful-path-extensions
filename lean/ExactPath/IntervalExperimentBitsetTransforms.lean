import ExactPath.IntervalExperimentBitsetKernel

namespace ExactPath.IntervalExperiment.Kernel

/-- All low columns of a16-by16 edge bitmap. Each of the4352 relevant bits is
verified independently in `IntervalExperimentBitsetColumns`. -/
def columnMask : Nat → Nat
  | 0 => 0
  | 1 => 1766874025136433896750911497805568136923323180981774075523881651146915841
  | 2 => 5300622075409301690252734493416704410769969542945322226571644953440747523
  | 3 => 12368118175955037277256380484638976958463262266872418528667171558028410887
  | 4 => 26503110377046508451263672467083522053849847714726611132858224767203737615
  | 5 => 54773094779229450799278256431972612244623018610434996341240331185554391071
  | 6 => 111313063583595335495307424361750792626169360401851766758004544022255697983
  | 7 => 224393001192327104887365760221307153389262043984685307591532969695658311807
  | 8 => 450552876409790643671482431940419874915447411150352389258589821042463539455
  | 9 => 902872626844717721239715775378645317967818145481686552592703523736073994751
  | 10 => 1807512127714571876376182462255096204072559614144354879260930929123294905343
  | 11 => 3616791129454280186649115836007997976282042551469691532597385739897736726527
  | 12 => 7235349132933696807194982583513801520701008426120364839270295361446620368895
  | 13 => 14472465139892530048286716078525408609538940175421711452616114604544387653631
  | 14 => 28946697153810196530470183068548622787214803674024404679307753090739922223103
  | 15 => 57895161181645529494837117048595051142566530671229791132691030063130991362047
  | 16 => 115792089237316195423570985008687907853269984665640564039457584007913129639935
  | _ => 0

def fullMask : Nat := 2^256-1
def rowMask (gap : Nat) : Nat := 2^(16*gap)-1

/-- Split ordered edges into below, crossing, and above the inserted interval. -/
def raisedMask (bits size gap : Nat) : Nat :=
  (bits &&& columnMask gap) |||
    ((bits &&& rowMask gap &&& (fullMask ^^^ columnMask gap)) <<< size) |||
    ((bits &&& (fullMask ^^^ rowMask gap)) <<< (17*size))

def shiftedMask (bits gap : Nat) : Nat := bits <<< (17*gap)

/-- All raw choices are retained. When the two inner reflection masks agree,
one membership test proves both choices. -/
def shiftRectangle (M : Nat → KeyTree) (n size : Nat) (outer inner : KeyTree) : Bool :=
  outer.all fun outerCode =>
    let es := decodeOrder (n-size-1) outerCode
    let directOuter := edgeMask es
    let reflectedOuter := edgeMask (reflectEdges (n-size-1) es)
    (cuts es size).all fun cut =>
      let otherGap := n-size-cut.gap
      let direct := raisedMask directOuter size cut.gap ||| 2^(edgeIndex cut.bridge)
      let reflected := raisedMask reflectedOuter size otherGap |||
        2^(edgeIndex (n-1-cut.bridge.2,n-1-cut.bridge.1))
      inner.all fun innerCode =>
        let fs := decodeOrder (size-1) innerCode
        let a := edgeMask fs
        let b := edgeMask (reflectEdges (size-1) fs)
        let left := (M n).contains (max (direct ||| shiftedMask a cut.gap)
          (reflected ||| shiftedMask b otherGap))
        if a==b then left else
          left && (M n).contains (max (direct ||| shiftedMask b cut.gap)
            (reflected ||| shiftedMask a otherGap))

end ExactPath.IntervalExperiment.Kernel
