import JBIG2Spec.HalftoneEquiv

namespace JBIG2.Encode.RoundTrip

/-- A reader holding exactly the emitted bytes supplies them unchanged to MQ. -/
theorem segment_of_rd {r : Reader} {bytes : List UInt8} (h : Rd r bytes) :
    Spec.MQEquiv.segment r.data r.pos r.stop = bytes := by
  have hr := Spec.HalftoneEquiv.rd_segment r
  apply List.ext_getElem
  · exact (rd_remaining hr).symm.trans (rd_remaining h)
  · intro i hi hj
    exact Option.some.inj ((hr.2 i hi).symm.trans (h.2 i hj))

end JBIG2.Encode.RoundTrip
