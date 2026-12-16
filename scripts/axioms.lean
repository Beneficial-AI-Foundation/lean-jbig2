/-
Axiom audit, run by `scripts/check-hygiene.sh` via `lake env lean scripts/axioms.lean`
(Plan.md section 3 rule 1, task 0.3; adapted from jpeg2000-lean@e8114f5).

Every top-level theorem of the project must depend only on `propext`, `Classical.choice` and
`Quot.sound` (CLAUDE.md "Integrity rules", Plan.md section 3).  The guard parses the output of
this file and fails on any other axiom (including `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler` and the auxiliary axioms `native_decide` creates), and on any
`#print axioms` line that produced no result.  `scripts/hygiene.py` also fails if a
non-private `theorem` in `JBIG2/` or `JBIG2Spec/` is not listed here.

To add a check: make sure the module is reachable from the imports below (the umbrellas
import every module), then add one line
    #print axioms Namespace.theorem_name
under a comment naming the task.  `#print axioms` also works on a `def` (useful for public
entry points).  This file is a shared registry (CLAUDE.md): subagents report the lines to add;
the orchestrator adds them.  It is outside the libraries and never imported.
-/
import JBIG2
import JBIG2Spec
import JBIG2Encode

/-! ## Guard self-check

Two theorems defined here so that the check exercises a real `#print axioms` result even
before the project has theorems: one with no axioms, one that uses all three allowed ones. -/

namespace AxiomsSelfCheck

/-- No axioms at all. -/
theorem noAxioms (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- Excluded middle: depends on `propext`, `Classical.choice`, `Quot.sound`. -/
theorem allowedAxioms (p : Prop) : p ∨ ¬p := Classical.em p

end AxiomsSelfCheck

#print axioms AxiomsSelfCheck.noAxioms
#print axioms AxiomsSelfCheck.allowedAxioms

/-! ## Project theorems (one line per top-level theorem, grouped by task) -/

-- Phase 0, task 0.2: limits (JBIG2/Limits.lean)
#print axioms JBIG2.Limits.work_fits
#print axioms JBIG2.Limits.check_ok_iff
#print axioms JBIG2.Limits.check_error
#print axioms JBIG2.Limits.check_eq_error_iff
#print axioms JBIG2.Limits.tight_le_default
#print axioms JBIG2.Limits.tight_pos

-- Phase 2, task 2.1: MQ decoder spec (JBIG2Spec/MQ.lean)
#print axioms JBIG2.Spec.MQ.freshContexts_eq_initContexts
#print axioms JBIG2.Spec.MQ.Contexts.get_of_length_le
#print axioms JBIG2.Spec.MQ.Contexts.put_of_length_le
#print axioms JBIG2.Spec.MQ.decodeFresh_eq_decodeAll
#print axioms JBIG2.Spec.MQ.qe_bounds
#print axioms JBIG2.Spec.MQ.qeAt_qe_bounds
#print axioms JBIG2.Spec.MQ.bit15_iff
#print axioms JBIG2.Spec.MQ.bytein_C_lt
#print axioms JBIG2.Spec.MQ.bytein_CT_le
#print axioms JBIG2.Spec.MQ.bytein_pos_le
#print axioms JBIG2.Spec.MQ.renormStep_A
#print axioms JBIG2.Spec.MQ.renormLoop_bit15
#print axioms JBIG2.Spec.MQ.renormd_fuel_suffices
#print axioms JBIG2.Spec.MQ.decode_A_range
#print axioms JBIG2.Spec.MQ.freshContexts_length
#print axioms JBIG2.Spec.MQ.freshContexts_get
#print axioms JBIG2.Spec.MQ.Contexts.put_length
#print axioms JBIG2.Spec.MQ.Contexts.get_put_self
#print axioms JBIG2.Spec.MQ.Contexts.get_put_ne
#print axioms JBIG2.Spec.MQ.bytein_A
#print axioms JBIG2.Spec.MQ.bytein_data
#print axioms JBIG2.Spec.MQ.lpsExchange_A
#print axioms JBIG2.Spec.MQ.decode_length

-- Phase 1, task 1.1: byte and bit readers (JBIG2/Bytes.lean)
#print axioms JBIG2.Reader.pos_le_size
#print axioms JBIG2.Reader.atEnd_iff
#print axioms JBIG2.Reader.withStage_spec
#print axioms JBIG2.Reader.u8_spec
#print axioms JBIG2.Reader.u16_spec
#print axioms JBIG2.Reader.u32_spec
#print axioms JBIG2.Reader.toSigned32_range
#print axioms JBIG2.Reader.i32_spec
#print axioms JBIG2.Reader.skip_spec
#print axioms JBIG2.Reader.take_spec
#print axioms JBIG2.Reader.subReader_spec
#print axioms JBIG2.Reader.u8_error_iff
#print axioms JBIG2.Reader.u16_error_iff
#print axioms JBIG2.Reader.u32_error_iff
#print axioms JBIG2.Reader.skip_error_iff
#print axioms JBIG2.Reader.take_error_iff
#print axioms JBIG2.Reader.u32_error
#print axioms JBIG2.rd_ofByteArray
#print axioms JBIG2.rd_withStage
#print axioms JBIG2.rd_get
#print axioms JBIG2.rd_remaining
#print axioms JBIG2.rd_atEnd
#print axioms JBIG2.rd_adv
#print axioms JBIG2.rd_u8
#print axioms JBIG2.rd_u16'
#print axioms JBIG2.rd_u32'
#print axioms JBIG2.rd_u16
#print axioms JBIG2.rd_u32
#print axioms JBIG2.toSigned32_fromSigned32
#print axioms JBIG2.rd_i32
#print axioms JBIG2.rd_skip
#print axioms JBIG2.rd_take
#print axioms JBIG2.bitOf_eq
#print axioms JBIG2.length_byteBits
#print axioms JBIG2.getElem_byteBits
#print axioms JBIG2.length_bitsOfList
#print axioms JBIG2.getElem_bitsOfList
#print axioms JBIG2.length_bitsOf
#print axioms JBIG2.getElem_bitsOf
#print axioms JBIG2.bitsOfList_append
#print axioms JBIG2.bitsToNat_append
#print axioms JBIG2.BitList.readBitsAux_ok
#print axioms JBIG2.BitReader.length_remBits
#print axioms JBIG2.BitReader.readBit_cons
#print axioms JBIG2.BitReader.readBit_nil
#print axioms JBIG2.BitReader.readBitsAux_ok
#print axioms JBIG2.BitReader.readBits_ok
#print axioms JBIG2.BitReader.peekBits_ok
#print axioms JBIG2.BitReader.remFrom_eq
#print axioms JBIG2.BitReader.peekBitsPadAux_eq
#print axioms JBIG2.BitReader.peekBitsPad_eq
#print axioms JBIG2.BitReader.skipBits_spec
#print axioms JBIG2.BitReader.skipBits_ok_iff
#print axioms JBIG2.BitReader.alignToByte_spec
#print axioms JBIG2.BitReader.toReader_alignToByte
#print axioms JBIG2.BitReader.toReader_ofReader
#print axioms JBIG2.BitReader.remBits_ofReader
#print axioms JBIG2.BitReader.remBits_ofByteArray
#print axioms JBIG2.BitReader.sim_toBitList
#print axioms JBIG2.BitReader.Sim.readBit
#print axioms JBIG2.BitReader.Sim.readBitsAux
#print axioms JBIG2.BitReader.Sim.readBits

-- wave 6: JBIG2/Segment.lean
#print axioms JBIG2.SegmentType.toCode_ofCode
#print axioms JBIG2.SegmentType.ofCode_toCode
#print axioms JBIG2.SegmentHeader.encodedSize_ge
#print axioms JBIG2.Adv.trans
#print axioms JBIG2.refWidth_eq
#print axioms JBIG2.readPage_spec
#print axioms JBIG2.readRefNum_spec
#print axioms JBIG2.readRefs_spec
#print axioms JBIG2.readRetention_spec
#print axioms JBIG2.readCount_spec
#print axioms JBIG2.parseHeader_spec
#print axioms JBIG2.parseHeader_progress
#print axioms JBIG2.parseHeader_referred_le
#print axioms JBIG2.parseHeader_retention_length

-- wave 6: JBIG2/Region.lean
#print axioms JBIG2.CombOp.ofNat?_toNat
#print axioms JBIG2.CombOp.toNat_lt
#print axioms JBIG2.CombOp.toNat_of_ofNat?
#print axioms JBIG2.CombOp.ofNat?_isSome_iff
#print axioms JBIG2.decodeRegionFlags_toNat
#print axioms JBIG2.decodeRegionFlags_ok
#print axioms JBIG2.parseRegionInfo_spec
#print axioms JBIG2.checkBitmapSize_ok_iff

-- wave 6: JBIG2/PageInfo.lean
#print axioms JBIG2.CombOp.ofNat4_toNat
#print axioms JBIG2.CombOp.ofNat4_ne_replace
#print axioms JBIG2.expectEnd_ok_iff
#print axioms JBIG2.parsePageInfo_spec
#print axioms JBIG2.parseEndOfStripe_spec
#print axioms JBIG2.parseEndOfPage_spec
#print axioms JBIG2.parseEndOfFile_spec
#print axioms JBIG2.readU32s_spec
#print axioms JBIG2.parseProfiles_spec
#print axioms JBIG2.parseExtension_spec

-- wave 6: JBIG2/MQ.lean
#print axioms JBIG2.MQ.qeTab_size
#print axioms JBIG2.MQ.freshContexts_size
#print axioms JBIG2.MQ.ctxGet_freshContexts
#print axioms JBIG2.MQ.freshContexts_eq_initContexts

-- wave 7: JBIG2/File.lean
#print axioms JBIG2.readPageCount_spec
#print axioms JBIG2.parseFileHeader_spec
#print axioms JBIG2.readData_spec
#print axioms JBIG2.readSegment_spec
#print axioms JBIG2.seqLoop_spec
#print axioms JBIG2.headerLoop_spec
#print axioms JBIG2.dataLoop_spec
#print axioms JBIG2.parseFile_fits
#print axioms JBIG2.parseFile_count
#print axioms JBIG2.parseEmbedded_spec
#print axioms JBIG2.dataReader_ok

-- wave 7: JBIG2/SegmentData.lean
#print axioms JBIG2.toSigned8_range
#print axioms JBIG2.toSigned8_fromSigned8
#print axioms JBIG2.fromSigned8_toSigned8
#print axioms JBIG2.toSigned5_fromSigned5
#print axioms JBIG2.fromSigned5_toSigned5
#print axioms JBIG2.readAT_spec
#print axioms JBIG2.readATs_spec
#print axioms JBIG2.decodeSymbolDictFlags_encode
#print axioms JBIG2.decodeSymbolDictFlags_ok
#print axioms JBIG2.parseSymbolDictHeader_spec
#print axioms JBIG2.CombOp.toNat_ofNat4
#print axioms JBIG2.CombOp.ofNat4_eq
#print axioms JBIG2.CombOp.toNat_lt_four
#print axioms JBIG2.decodeTextFlags_encode
#print axioms JBIG2.decodeTextFlags_ok
#print axioms JBIG2.decodeTextHuffFlags_encode
#print axioms JBIG2.decodeTextHuffFlags_ok
#print axioms JBIG2.readTextHuff_spec
#print axioms JBIG2.parseTextRegionHeader_spec
#print axioms JBIG2.decodePatternFlags_encode
#print axioms JBIG2.parsePatternDictHeader_spec
#print axioms JBIG2.decodeHalftoneFlags_encode
#print axioms JBIG2.decodeHalftoneFlags_ok
#print axioms JBIG2.parseHalftoneHeader_spec
#print axioms JBIG2.decodeGenericFlags_encode
#print axioms JBIG2.decodeGenericFlags_ok
#print axioms JBIG2.parseGenericRegionHeader_spec
#print axioms JBIG2.decodeRefineFlags_encode
#print axioms JBIG2.decodeRefineFlags_ok
#print axioms JBIG2.parseRefineRegionHeader_spec
#print axioms JBIG2.decodeCodeTableFlags_encode
#print axioms JBIG2.parseCodeTableHeader_spec
#print axioms JBIG2.parseColourPalette_error

-- wave 7: JBIG2Spec/MQTable.lean
#print axioms JBIG2.Spec.MQTable.mkEntry_agree
#print axioms JBIG2.Spec.MQTable.entry_eq
#print axioms JBIG2.Spec.MQTable.qeTab_agree
#print axioms JBIG2.Spec.MQTable.stateOf_packCx
#print axioms JBIG2.Spec.MQTable.stateOf_zero

-- wave 7: JBIG2Spec/MQEquiv.lean
#print axioms JBIG2.Spec.MQEquiv.byteAt_lt
#print axioms JBIG2.Spec.MQEquiv.bytein_sim
#print axioms JBIG2.Spec.MQEquiv.bit_fast
#print axioms JBIG2.Spec.MQEquiv.bytein_cx
#print axioms JBIG2.Spec.MQEquiv.spec_bytein_CT
#print axioms JBIG2.Spec.MQEquiv.renormStep_sim
#print axioms JBIG2.Spec.MQEquiv.renormLoop_sim
#print axioms JBIG2.Spec.MQEquiv.renormd_sim
#print axioms JBIG2.Spec.MQEquiv.renormLoop_bit
#print axioms JBIG2.Spec.MQEquiv.renormd_bit
#print axioms JBIG2.Spec.MQEquiv.ctxSet_size
#print axioms JBIG2.Spec.MQEquiv.ctxGet_ctxSet
#print axioms JBIG2.Spec.MQEquiv.contexts_get_put
#print axioms JBIG2.Spec.MQEquiv.cxRel_set
#print axioms JBIG2.Spec.MQEquiv.mps_fast
#print axioms JBIG2.Spec.MQEquiv.renormS_eq
#print axioms JBIG2.Spec.MQEquiv.ctxSet_ctxGet
#print axioms JBIG2.Spec.MQEquiv.step_eq_ref
#print axioms JBIG2.Spec.MQEquiv.decode_sim
#print axioms JBIG2.Spec.MQEquiv.decodeList_sim
#print axioms JBIG2.Spec.MQEquiv.segment_byteAt
#print axioms JBIG2.Spec.MQEquiv.toList_eq_data_toList
#print axioms JBIG2.Spec.MQEquiv.segment_full
#print axioms JBIG2.Spec.MQEquiv.init_sim
#print axioms JBIG2.Spec.MQEquiv.initContexts_size
#print axioms JBIG2.Spec.MQEquiv.initContexts_rel
#print axioms JBIG2.Spec.MQEquiv.decode_init_eq
#print axioms JBIG2.Spec.MQEquiv.decodeAll_eq
#print axioms JBIG2.Spec.MQEquiv.renormStep_a
#print axioms JBIG2.Spec.MQEquiv.renormLoop_a_range
#print axioms JBIG2.Spec.MQEquiv.renormd_fuel_suffices_fast
#print axioms JBIG2.Spec.MQEquiv.decode_a_range
#print axioms JBIG2.Spec.MQEquiv.freshContexts_rel
#print axioms JBIG2.Spec.MQEquiv.decodeFresh_init_eq
#print axioms JBIG2.Spec.MQEquiv.decodeFresh_eq
#print axioms JBIG2.Spec.MQEquiv.ofReader_eq

-- wave 7: JBIG2Spec/MQRoundTrip.lean
#print axioms JBIG2.Spec.MQRoundTrip.run_Q
#print axioms JBIG2.Spec.MQRoundTrip.dec_many
#print axioms JBIG2.Spec.MQRoundTrip.roundTrip
#print axioms JBIG2.Spec.MQRoundTrip.decodeAll_append_marker
#print axioms JBIG2.Spec.MQRoundTrip.roundTripT88
#print axioms JBIG2.Spec.MQRoundTrip.roundTripFresh

-- wave 8: JBIG2Spec/IntCode.lean
#print axioms JBIG2.Spec.IntCode.Proc.run_leaves
#print axioms JBIG2.Spec.IntCode.Proc.leaves_bind
#print axioms JBIG2.Spec.IntCode.Proc.leaves_mono
#print axioms JBIG2.Spec.IntCode.Proc.asks_bind
#print axioms JBIG2.Spec.IntCode.Proc.asks_mono
#print axioms JBIG2.Spec.IntCode.Proc.leaves_all
#print axioms JBIG2.Spec.IntCode.decodeMany_append
#print axioms JBIG2.Spec.IntCode.run_mqStep_of_follow
#print axioms JBIG2.Spec.IntCode.iaxProc_leaves
#print axioms JBIG2.Spec.IntCode.decodeIAx_bound
#print axioms JBIG2.Spec.IntCode.iaidProc_leaves
#print axioms JBIG2.Spec.IntCode.decodeIAID_lt
#print axioms JBIG2.Spec.IntCode.iaxProc_asks
#print axioms JBIG2.Spec.IntCode.iaidProc_asks

-- wave 8: JBIG2Spec/SegmentRoundTrip.lean
#print axioms JBIG2.Spec.SegmentRoundTrip.bitsLSB_bitsByte
#print axioms JBIG2.Spec.SegmentRoundTrip.bitsByte_lt
#print axioms JBIG2.Spec.SegmentRoundTrip.take5_bitsLSB
#print axioms JBIG2.Spec.SegmentRoundTrip.take5_bitsLSB_bitsByte
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_readRetention
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_readRefNum
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_readRefs
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_readPage
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_readCount
#print axioms JBIG2.Spec.SegmentRoundTrip.flags_decode
#print axioms JBIG2.Spec.SegmentRoundTrip.parseHeader_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.parseHeader_serialise
#print axioms JBIG2.Spec.SegmentRoundTrip.fileId_be32
#print axioms JBIG2.Spec.SegmentRoundTrip.parseFileHeader_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.decodePageFlags_encode
#print axioms JBIG2.Spec.SegmentRoundTrip.rd_expectEnd
#print axioms JBIG2.Spec.SegmentRoundTrip.parsePageInfo_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.parseEndOfStripe_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.parseEndOfPage_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.parseEndOfFile_rd
#print axioms JBIG2.Spec.SegmentRoundTrip.parseFileHeader_serialise
#print axioms JBIG2.Spec.SegmentRoundTrip.parsePageInfo_serialise
#print axioms JBIG2.Spec.SegmentRoundTrip.parseEndOfStripe_serialise

-- wave 8: JBIG2Spec/SegmentDataRoundTrip.lean
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_byte
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_regionInfo
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_readATs
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_readATs'
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_readTextHuff
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseRegionInfo_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_symbolDictHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseSymbolDictHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_textRegionHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseTextRegionHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_patternDictHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parsePatternDictHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_halftoneHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseHalftoneHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_genericRegionHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseGenericRegionHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_refineRegionHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseRefineRegionHeader_ser
#print axioms JBIG2.Spec.SegmentDataRoundTrip.rd_codeTableHeader
#print axioms JBIG2.Spec.SegmentDataRoundTrip.parseCodeTableHeader_ser

-- wave 8: JBIG2/Structure.lean
#print axioms JBIG2.Structure.ref_lt
#print axioms JBIG2.Structure.ref_lt_size
#print axioms JBIG2.Structure.ref_allowed
#print axioms JBIG2.Structure.pageInfo_le
#print axioms JBIG2.Structure.pageInfo_type
#print axioms JBIG2.Structure.mem_refsFin
#print axioms JBIG2.Structure.refsFin_val
#print axioms JBIG2.valid_push
#print axioms JBIG2.valid_empty
#print axioms JBIG2.loop_segs
#print axioms JBIG2.validateV_segs
#print axioms JBIG2.validate_ok_iff
#print axioms JBIG2.validate_segs
#print axioms JBIG2.validate_error_stage

-- wave 9: JBIG2/IntDecode.lean
#print axioms JBIG2.IntDecode.IAxKind.offset_add_le
#print axioms JBIG2.IntDecode.IAxKind.offset_disjoint
#print axioms JBIG2.IntDecode.ranges_eq
#print axioms JBIG2.IntDecode.decodeIAx_bound
#print axioms JBIG2.IntDecode.and_idMask_lt
#print axioms JBIG2.IntDecode.decodeIAID_lt
#print axioms JBIG2.IntDecode.nextPrev_lt
#print axioms JBIG2.IntDecode.nextPrev_toNat

-- wave 11: JBIG2Spec/IntCodeRoundTrip.lean
#print axioms JBIG2.Spec.IntCodeRoundTrip.follow_append
#print axioms JBIG2.Spec.IntCodeRoundTrip.follow_bind
#print axioms JBIG2.Spec.IntCodeRoundTrip.label_snd
#print axioms JBIG2.Spec.IntCodeRoundTrip.label_snd_exact
#print axioms JBIG2.Spec.IntCodeRoundTrip.decodeMany_length
#print axioms JBIG2.Spec.IntCodeRoundTrip.runN_mqStep_of_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.flatMap_label_snd
#print axioms JBIG2.Spec.IntCodeRoundTrip.runN_fresh_roundTrip
#print axioms JBIG2.Spec.IntCodeRoundTrip.readBits_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.iaidBits_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.selectRange_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.prefixFor_ranges
#print axioms JBIG2.Spec.IntCodeRoundTrip.iaxProc_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.iaxProc_follow_append
#print axioms JBIG2.Spec.IntCodeRoundTrip.iaidProc_follow
#print axioms JBIG2.Spec.IntCodeRoundTrip.iaidProc_follow_append
#print axioms JBIG2.Spec.IntCodeRoundTrip.c3_iax_roundTrip
#print axioms JBIG2.Spec.IntCodeRoundTrip.c3_iax_roundTrip_seq
#print axioms JBIG2.Spec.IntCodeRoundTrip.c3_iaid_roundTrip
#print axioms JBIG2.Spec.IntCodeRoundTrip.c3_iaid_roundTrip_seq

-- wave 11: JBIG2Spec/IntCodeEquiv.lean
#print axioms JBIG2.Spec.IntCodeEquiv.Frame.refl
#print axioms JBIG2.Spec.IntCodeEquiv.Frame.trans
#print axioms JBIG2.Spec.IntCodeEquiv.sliceRel_frame
#print axioms JBIG2.Spec.IntCodeEquiv.put_get_self
#print axioms JBIG2.Spec.IntCodeEquiv.decode_local
#print axioms JBIG2.Spec.IntCodeEquiv.decode_cx
#print axioms JBIG2.Spec.IntCodeEquiv.cxRel_cxOf
#print axioms JBIG2.Spec.IntCodeEquiv.decode_slice
#print axioms JBIG2.Spec.IntCodeEquiv.run_slice
#print axioms JBIG2.Spec.IntCodeEquiv.run_bind
#print axioms JBIG2.Spec.IntCodeEquiv.decodeIAx_eq_run
#print axioms JBIG2.Spec.IntCodeEquiv.decodeIAID_eq_run
#print axioms JBIG2.Spec.IntCodeEquiv.spec_decodeIAx_eq
#print axioms JBIG2.Spec.IntCodeEquiv.spec_decodeIAID_eq
#print axioms JBIG2.Spec.IntCodeEquiv.c3_iax_fast_eq
#print axioms JBIG2.Spec.IntCodeEquiv.c3_iaid_fast_eq
#print axioms JBIG2.Spec.IntCodeEquiv.regs_init
#print axioms JBIG2.Spec.IntCodeEquiv.sliceRel_fresh
#print axioms JBIG2.Spec.IntCodeEquiv.c3_iax_layout
#print axioms JBIG2.Spec.IntCodeEquiv.c3_iaid_layout
#print axioms JBIG2.Spec.IntCodeEquiv.call_layout
#print axioms JBIG2.Spec.IntCodeEquiv.c3_interleaved_rel
#print axioms JBIG2.Spec.IntCodeEquiv.layoutRel_init
#print axioms JBIG2.Spec.IntCodeEquiv.c3_interleaved
#print axioms JBIG2.Spec.IntCodeEquiv.c3_decodeIntsFresh
#print axioms JBIG2.Spec.IntCodeEquiv.c3_decodeIdsFresh

-- wave 11: JBIG2/Bitmap.lean
#print axioms JBIG2.Bitmap.bitAt_eq
#print axioms JBIG2.Bitmap.maskAt_toNat
#print axioms JBIG2.Bitmap.bitAt_setBitAt
#print axioms JBIG2.Bitmap.bitAt_and
#print axioms JBIG2.Bitmap.bitAt_or
#print axioms JBIG2.Bitmap.bitAt_zero
#print axioms JBIG2.Bitmap.bitAt_ff
#print axioms JBIG2.Bitmap.bitAt_headMask
#print axioms JBIG2.Bitmap.byteArray_size_set
#print axioms JBIG2.Bitmap.byteArray_getElem_set
#print axioms JBIG2.Bitmap.byteArray_getElem_push
#print axioms JBIG2.Bitmap.size_pushN
#print axioms JBIG2.Bitmap.getElem_pushN
#print axioms JBIG2.Bitmap.index_lt
#print axioms JBIG2.Bitmap.index_inj
#print axioms JBIG2.Bitmap.div8_lt_strideOf
#print axioms JBIG2.Bitmap.width_set
#print axioms JBIG2.Bitmap.height_set
#print axioms JBIG2.Bitmap.size_set
#print axioms JBIG2.Bitmap.width_setByte
#print axioms JBIG2.Bitmap.height_setByte
#print axioms JBIG2.Bitmap.size_setByte
#print axioms JBIG2.Bitmap.width_alloc
#print axioms JBIG2.Bitmap.height_alloc
#print axioms JBIG2.Bitmap.get_eq_false
#print axioms JBIG2.Bitmap.get_alloc
#print axioms JBIG2.Bitmap.new_eq
#print axioms JBIG2.Bitmap.new_ok
#print axioms JBIG2.Bitmap.eq_alloc_of_new
#print axioms JBIG2.Bitmap.new_error
#print axioms JBIG2.Bitmap.get_set
#print axioms JBIG2.Bitmap.get_set_self
#print axioms JBIG2.Bitmap.get_set_ne
#print axioms JBIG2.Bitmap.set_outside
#print axioms JBIG2.Bitmap.getI_eq
#print axioms JBIG2.Bitmap.bitAt_byteAt
#print axioms JBIG2.Bitmap.bitAt_rowByte
#print axioms JBIG2.Bitmap.get_setByte

-- wave 11: JBIG2Spec/Bitmap.lean
#print axioms JBIG2.CombOp.apply_table
#print axioms JBIG2.CombOp.apply_replace
#print axioms JBIG2.Spec.Bitmap.wf_new
#print axioms JBIG2.Spec.Bitmap.wf_ofFn
#print axioms JBIG2.Spec.Bitmap.width_set
#print axioms JBIG2.Spec.Bitmap.height_set
#print axioms JBIG2.Spec.Bitmap.wf_set
#print axioms JBIG2.Spec.Bitmap.get_eq_false
#print axioms JBIG2.Spec.Bitmap.get_ofFn
#print axioms JBIG2.Spec.Bitmap.get_new
#print axioms JBIG2.Spec.Bitmap.get_set
#print axioms JBIG2.Spec.Bitmap.get_set_self
#print axioms JBIG2.Spec.Bitmap.get_set_ne
#print axioms JBIG2.Spec.Bitmap.getI_eq
#print axioms JBIG2.Spec.Bitmap.ext
#print axioms JBIG2.Spec.Bitmap.eq_ofFn
#print axioms JBIG2.Bitmap.toSpec_width
#print axioms JBIG2.Bitmap.toSpec_height
#print axioms JBIG2.Bitmap.toSpec_wf
#print axioms JBIG2.Bitmap.toSpec_get
#print axioms JBIG2.Bitmap.toSpec_getI
#print axioms JBIG2.Bitmap.toSpec_set
#print axioms JBIG2.Bitmap.toSpec_setByte
#print axioms JBIG2.Bitmap.toSpec_alloc
#print axioms JBIG2.Bitmap.toSpec_new

-- wave 13: JBIG2/Combine.lean

-- wave 13: JBIG2Spec/CombineEquiv.lean
#print axioms JBIG2.Spec.Bitmap.width_combine
#print axioms JBIG2.Spec.Bitmap.height_combine
#print axioms JBIG2.Spec.Bitmap.get_combine_of_not_covers
#print axioms JBIG2.Bitmap.bitAt_xor
#print axioms JBIG2.Bitmap.bitAt_combineByte
#print axioms JBIG2.Bitmap.bitAt_mergeByte
#print axioms JBIG2.Bitmap.bitAt_colMask
#print axioms JBIG2.Bitmap.bitAt_alignByte
#print axioms JBIG2.Bitmap.bitAt_alignRow
#print axioms JBIG2.Bitmap.get_combineRow
#print axioms JBIG2.Bitmap.width_combineRow
#print axioms JBIG2.Bitmap.height_combineRow
#print axioms JBIG2.Bitmap.width_combineRows
#print axioms JBIG2.Bitmap.height_combineRows
#print axioms JBIG2.Bitmap.get_combineRows
#print axioms JBIG2.Bitmap.width_combine
#print axioms JBIG2.Bitmap.height_combine
#print axioms JBIG2.Bitmap.get_combine
#print axioms JBIG2.Bitmap.c5_combine
#print axioms JBIG2.Bitmap.c5_frame

-- wave 13: JBIG2Spec/Generic.lean
#print axioms JBIG2.Spec.Generic.decode_isSome
#print axioms JBIG2.Spec.Generic.pixelLoop_dims
#print axioms JBIG2.Spec.Generic.copyLoop_dims
#print axioms JBIG2.Spec.Generic.rowLoop_dims
#print axioms JBIG2.Spec.Generic.decode_dims
#print axioms JBIG2.Spec.Generic.offsets_length
#print axioms JBIG2.Spec.Generic.offsets_causal
#print axioms JBIG2.Spec.Generic.validate_causal
#print axioms JBIG2.Spec.Generic.contextOf_lt
#print axioms JBIG2.Spec.Generic.sltpContext_lt
#print axioms JBIG2.Spec.Generic.nominalAT_ok

-- wave 13: JBIG2Spec/Huffman.lean
#print axioms JBIG2.Spec.Huffman.isPrefixCode_iff
#print axioms JBIG2.Spec.Huffman.readValue_length
#print axioms JBIG2.Spec.Huffman.decodeFrom_length
#print axioms JBIG2.Spec.Huffman.decode_length_lt
#print axioms JBIG2.Spec.Huffman.bitsToNat_acc
#print axioms JBIG2.Spec.Huffman.bitsToNat_lt
#print axioms JBIG2.Spec.Huffman.length_codeBits
#print axioms JBIG2.Spec.Huffman.bitsToNat_codeBits
#print axioms JBIG2.Spec.Huffman.codeBits_prefix
#print axioms JBIG2.Spec.Huffman.assignAtLen_canonLe
#print axioms JBIG2.Spec.Huffman.map_none_canonLe
#print axioms JBIG2.Spec.Huffman.assignLoop_canonLe
#print axioms JBIG2.Spec.Huffman.assignPrefixCodes_eq
#print axioms JBIG2.Spec.Huffman.firstCode_double
#print axioms JBIG2.Spec.Huffman.firstCode_ge
#print axioms JBIG2.Spec.Huffman.cnt_cons
#print axioms JBIG2.Spec.Huffman.mem_canonLe
#print axioms JBIG2.Spec.Huffman.canonLe_pairwise
#print axioms JBIG2.Spec.Huffman.mem_finish
#print axioms JBIG2.Spec.Huffman.finish_prefixFree
#print axioms JBIG2.Spec.Huffman.assignCodes_prefixFree

-- wave 13: JBIG2Spec/HuffmanTables.lean
#print axioms JBIG2.Spec.Huffman.tableB1_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB2_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB3_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB4_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB5_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB6_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB7_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB8_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB9_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB10_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB11_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB12_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB13_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB14_prefixCode
#print axioms JBIG2.Spec.Huffman.tableB15_prefixCode

-- wave 13: JBIG2Spec/MmrTables.lean
#print axioms JBIG2.Spec.Mmr.modeCodes_prefixFree
#print axioms JBIG2.Spec.Mmr.whiteCodes_prefixFree
#print axioms JBIG2.Spec.Mmr.blackCodes_prefixFree
#print axioms JBIG2.Spec.Mmr.runCodes_prefixFree
#print axioms JBIG2.Spec.Mmr.terminating_values
#print axioms JBIG2.Spec.Mmr.makeUp_values
#print axioms JBIG2.Spec.Mmr.extendedMakeUp_values
#print axioms JBIG2.Spec.Mmr.code_lengths
#print axioms JBIG2.Spec.Mmr.lookup_of_mem
#print axioms JBIG2.Spec.Mmr.lookup_eofb

-- wave 13: JBIG2Spec/Mmr.lean
#print axioms JBIG2.Spec.Mmr.length_paint
#print axioms JBIG2.Spec.Mmr.decodeRow_length
#print axioms JBIG2.Spec.Mmr.decodeRows_wf
#print axioms JBIG2.Spec.Mmr.decode_wf

-- wave 14: JBIG2/Generic.lean
#print axioms JBIG2.Generic.validate_toSpec

-- wave 14: JBIG2Spec/GenericRoundTrip.lean
#print axioms JBIG2.Spec.GenericRoundTrip.pixelAt_congr
#print axioms JBIG2.Spec.GenericRoundTrip.contextOf_congr
#print axioms JBIG2.Spec.GenericRoundTrip.agreeBefore_set
#print axioms JBIG2.Spec.GenericRoundTrip.agreeBefore_nextRow
#print axioms JBIG2.Spec.GenericRoundTrip.pixelLoop_rt
#print axioms JBIG2.Spec.GenericRoundTrip.typical_get
#print axioms JBIG2.Spec.GenericRoundTrip.copyLoop_rt
#print axioms JBIG2.Spec.GenericRoundTrip.decodeMany_split
#print axioms JBIG2.Spec.GenericRoundTrip.rowLoop_rt
#print axioms JBIG2.Spec.GenericRoundTrip.decode_encode
#print axioms JBIG2.Spec.GenericRoundTrip.c6_generic_roundTrip
#print axioms JBIG2.Spec.GenericRoundTrip.skipZero_none

-- wave 14: JBIG2Encode/Mmr.lean (C7, encoder side; not required by the guard)
#print axioms JBIG2.Encode.Mmr.readRun_runBits
#print axioms JBIG2.Encode.Mmr.decodeRow_encodeRow
#print axioms JBIG2.Encode.Mmr.decodeRows_encodeRows
#print axioms JBIG2.Encode.Mmr.decode_encode

-- wave 14: JBIG2/Huffman.lean
#print axioms JBIG2.Huffman.size_fillRange
#print axioms JBIG2.Huffman.size_buildEntries
#print axioms JBIG2.Huffman.allOK_set
#print axioms JBIG2.Huffman.allOK_fillRange
#print axioms JBIG2.Huffman.allOK_addCode
#print axioms JBIG2.Huffman.allOK_buildEntries
#print axioms JBIG2.Huffman.peekBitsPad_lt

-- wave 14: JBIG2Spec/HuffmanEquiv.lean
#print axioms JBIG2.Spec.HuffmanEquiv.codeBits_add_mul
#print axioms JBIG2.Spec.HuffmanEquiv.codeBits_bitsToNat
#print axioms JBIG2.Spec.HuffmanEquiv.bitsToNat_inj
#print axioms JBIG2.Spec.HuffmanEquiv.bitsToNat_take_div
#print axioms JBIG2.Spec.HuffmanEquiv.take_window
#print axioms JBIG2.Spec.HuffmanEquiv.length_window
#print axioms JBIG2.Spec.HuffmanEquiv.prefix_mem_eq
#print axioms JBIG2.Spec.HuffmanEquiv.lookup_none
#print axioms JBIG2.Spec.HuffmanEquiv.lookup_some
#print axioms JBIG2.Spec.HuffmanEquiv.decode_of_mem
#print axioms JBIG2.Spec.HuffmanEquiv.decodeFrom_sound
#print axioms JBIG2.Spec.HuffmanEquiv.decode_sound
#print axioms JBIG2.Spec.HuffmanEquiv.finish_len
#print axioms JBIG2.Spec.HuffmanEquiv.assignCodes_wellCoded
#print axioms JBIG2.Spec.HuffmanEquiv.readBitsAux_le
#print axioms JBIG2.Spec.HuffmanEquiv.readBits_spec
#print axioms JBIG2.Spec.HuffmanEquiv.readValueR_rel
#print axioms JBIG2.Spec.HuffmanEquiv.rel_trans
#print axioms JBIG2.Spec.HuffmanEquiv.finishHit_rel
#print axioms JBIG2.Spec.HuffmanEquiv.entry_hit
#print axioms JBIG2.Spec.HuffmanEquiv.slow_hit
#print axioms JBIG2.Spec.HuffmanEquiv.FastTable.decode_rel
#print axioms JBIG2.Spec.HuffmanEquiv.c4_huffman_fast_rel
#print axioms JBIG2.Spec.HuffmanEquiv.c4_huffman_fast_eq
#print axioms JBIG2.Spec.HuffmanEquiv.c4_ofTable
#print axioms JBIG2.Spec.HuffmanEquiv.readNormalLines_spec
#print axioms JBIG2.Spec.HuffmanEquiv.parseUserLines_spec
#print axioms JBIG2.Spec.HuffmanEquiv.parseUserLines_limit

-- wave 15: JBIG2Spec/Refine.lean
#print axioms JBIG2.Spec.Refine.decode_isSome
#print axioms JBIG2.Spec.Refine.pixelLoop_dims
#print axioms JBIG2.Spec.Refine.rowLoop_dims
#print axioms JBIG2.Spec.Refine.decode_dims
#print axioms JBIG2.Spec.Refine.offsets_length
#print axioms JBIG2.Spec.Refine.offsets_causal
#print axioms JBIG2.Spec.Refine.validate_causal
#print axioms JBIG2.Spec.Refine.refContext_lt
#print axioms JBIG2.Spec.Refine.contextOf_lt
#print axioms JBIG2.Spec.Refine.contextOf_lt_contextCount
#print axioms JBIG2.Spec.Refine.sltpContext_lt
#print axioms JBIG2.Spec.Refine.nominalAT_ok

-- wave 15: JBIG2/Mmr.lean
#print axioms JBIG2.Mmr.size_fillRange
#print axioms JBIG2.Mmr.size_buildEntries
#print axioms JBIG2.Mmr.allOK_set
#print axioms JBIG2.Mmr.allOK_fillRange
#print axioms JBIG2.Mmr.allOK_addCode
#print axioms JBIG2.Mmr.allOK_buildEntries
#print axioms JBIG2.Mmr.runTable_codes
-- wave 15: JBIG2Spec/GenericEquiv.lean (task 3.6, C6 first half)
#print axioms JBIG2.Spec.GenericEquiv.step_sim
#print axioms JBIG2.Spec.GenericEquiv.skipAt_toSpec
#print axioms JBIG2.Spec.GenericEquiv.contextOf_toSpec
#print axioms JBIG2.Spec.GenericEquiv.generalRow_sim
#print axioms JBIG2.Spec.GenericEquiv.copyRow_dims
#print axioms JBIG2.Spec.GenericEquiv.copyRow_get
#print axioms JBIG2.Spec.GenericEquiv.copyLoop_get
#print axioms JBIG2.Spec.GenericEquiv.copyRow_toSpec
#print axioms JBIG2.Spec.GenericEquiv.context_testBit
#print axioms JBIG2.Spec.GenericEquiv.contextOf_testBit
#print axioms JBIG2.Spec.GenericEquiv.context_eq
#print axioms JBIG2.Spec.GenericEquiv.shl_testBit
#print axioms JBIG2.Spec.GenericEquiv.bit_testBit
#print axioms JBIG2.Spec.GenericEquiv.bitAt_toUInt8
#print axioms JBIG2.Spec.GenericEquiv.rowReg_shift
#print axioms JBIG2.Spec.GenericEquiv.rowReg_load
#print axioms JBIG2.Spec.GenericEquiv.rowReg_start
#print axioms JBIG2.Spec.GenericEquiv.rowAbove_bits
#print axioms JBIG2.Spec.GenericEquiv.getI_set_ne
#print axioms JBIG2.Spec.GenericEquiv.getI_set_self
#print axioms JBIG2.Spec.GenericEquiv.FastInv.regs
#print axioms JBIG2.Spec.GenericEquiv.getI_agree
#print axioms JBIG2.Spec.GenericEquiv.ob_next
#print axioms JBIG2.Spec.GenericEquiv.rowFun_set
#print axioms JBIG2.Spec.GenericEquiv.fastInv_shift
#print axioms JBIG2.Spec.GenericEquiv.fastInv_load
#print axioms JBIG2.Spec.GenericEquiv.toSpec_last
#print axioms JBIG2.Spec.GenericEquiv.toSpec_aligned
#print axioms JBIG2.Spec.GenericEquiv.fastRow_sim
#print axioms JBIG2.Spec.GenericEquiv.fastInv_start
#print axioms JBIG2.Spec.GenericEquiv.rowLoop_sim
#print axioms JBIG2.Spec.GenericEquiv.c6_generic_fast_rel
#print axioms JBIG2.Spec.GenericEquiv.c6_generic_fast_eq
#print axioms JBIG2.Spec.GenericEquiv.c6_generic_fast_some
#print axioms JBIG2.Spec.GenericEquiv.contextCount_toSpec
#print axioms JBIG2.Spec.GenericEquiv.c6_decodeRegion
#print axioms JBIG2.Spec.GenericEquiv.c6_decodeRegion_complete
-- wave 16: JBIG2Spec/RefineRoundTrip.lean (4.3)
#print axioms JBIG2.Spec.RefineRoundTrip.contextOf_congr
#print axioms JBIG2.Spec.RefineRoundTrip.rowTypical_implicit
#print axioms JBIG2.Spec.RefineRoundTrip.pixelLoop_rt
#print axioms JBIG2.Spec.RefineRoundTrip.rowLoop_rt
#print axioms JBIG2.Spec.RefineRoundTrip.decode_encode
#print axioms JBIG2.Spec.RefineRoundTrip.c8_refine_roundTrip
#print axioms JBIG2.Encode.Refine.encodeBytes

-- wave 16: JBIG2/Refine.lean
#print axioms JBIG2.Refine.validate_toSpec

-- wave 16: JBIG2/Page.lean
#print axioms JBIG2.Bitmap.height_growTo
#print axioms JBIG2.Bitmap.height_cropTo

-- wave 16: JBIG2Spec/MmrEquiv.lean (C7)
#print axioms JBIG2.Spec.MmrEquiv.peekPad_eq
#print axioms JBIG2.Spec.MmrEquiv.Fwd.refl
#print axioms JBIG2.Spec.MmrEquiv.Fwd.trans
#print axioms JBIG2.Spec.MmrEquiv.Base.fwd
#print axioms JBIG2.Spec.MmrEquiv.readCode_rel
#print axioms JBIG2.Spec.MmrEquiv.readRun_rel
#print axioms JBIG2.Spec.MmrEquiv.refB1B2_spec
#print axioms JBIG2.Spec.MmrEquiv.changesOf_eq
#print axioms JBIG2.Spec.MmrEquiv.get_paint
#print axioms JBIG2.Spec.MmrEquiv.rowOf_paint
#print axioms JBIG2.Spec.MmrEquiv.decodeRow_eq
#print axioms JBIG2.Spec.MmrEquiv.decodeRows_eq
#print axioms JBIG2.Spec.MmrEquiv.ERel.mono
#print axioms JBIG2.Spec.MmrEquiv.decodeRow_rel
#print axioms JBIG2.Spec.MmrEquiv.decodeRows_rel
#print axioms JBIG2.Spec.MmrEquiv.skipEofb_rel
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_fast_eq
#print axioms JBIG2.Spec.MmrEquiv.bitsOfList_packBits
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_spec_roundTrip_tail
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_spec_roundTrip
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_roundTrip

-- wave 17: JBIG2Spec/HuffmanRoundTrip.lean (C4 inversion)
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_sound
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_eq_none_iff
#print axioms JBIG2.Spec.HuffmanRoundTrip.offsetFor_spec
#print axioms JBIG2.Spec.HuffmanRoundTrip.readValue_offset
#print axioms JBIG2.Spec.HuffmanRoundTrip.code_ne_nil
#print axioms JBIG2.Spec.HuffmanRoundTrip.c4_huffman_roundTrip
#print axioms JBIG2.Spec.HuffmanRoundTrip.decode_encode
#print axioms JBIG2.Spec.HuffmanRoundTrip.decodeSeq_encodeSeq
#print axioms JBIG2.Spec.HuffmanRoundTrip.decodeSeq_encodeMany
#print axioms JBIG2.Spec.HuffmanRoundTrip.c4_huffman_fast_roundTrip
#print axioms JBIG2.Spec.HuffmanRoundTrip.c4_huffman_fast_roundTrip_bytes
#print axioms JBIG2.Spec.HuffmanRoundTrip.mem_assignCodes
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_isSome_of_line
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_oob_isSome
#print axioms JBIG2.Spec.HuffmanRoundTrip.chain_covers
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_isSome_of_chain
#print axioms JBIG2.Spec.HuffmanRoundTrip.complete_of_shape
#print axioms JBIG2.Spec.HuffmanRoundTrip.line_mem_of_assignCodes
#print axioms JBIG2.Spec.HuffmanRoundTrip.encode_none_of_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB1_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB1_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB2_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB2_oob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB3_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB3_oob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB4_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB4_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB5_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB5_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB6_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB6_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB7_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB7_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB8_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB8_oob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB9_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB9_oob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB10_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB10_oob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB11_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB11_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB12_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB12_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB13_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB13_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB14_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB14_noOob
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB15_complete
#print axioms JBIG2.Spec.HuffmanRoundTrip.tableB15_noOob

-- wave 17: JBIG2Spec/RefineEquiv.lean (C8 fast = spec)
#print axioms JBIG2.Spec.RefineEquiv.tri_eq
#print axioms JBIG2.Spec.RefineEquiv.window_tri
#print axioms JBIG2.Spec.RefineEquiv.contextList_nil
#print axioms JBIG2.Spec.RefineEquiv.contextList_eq
#print axioms JBIG2.Spec.RefineEquiv.contextOf_toSpec
#print axioms JBIG2.Spec.RefineEquiv.implicitAt_toSpec
#print axioms JBIG2.Spec.RefineEquiv.generalRow_sim
#print axioms JBIG2.Spec.RefineEquiv.refReg_shift
#print axioms JBIG2.Spec.RefineEquiv.refReg_load
#print axioms JBIG2.Spec.RefineEquiv.refByte_bits
#print axioms JBIG2.Spec.RefineEquiv.refReg_start
#print axioms JBIG2.Spec.RefineEquiv.refInv_start
#print axioms JBIG2.Spec.RefineEquiv.refInv_shift
#print axioms JBIG2.Spec.RefineEquiv.refInv_load
#print axioms JBIG2.Spec.RefineEquiv.regs_of
#print axioms JBIG2.Spec.RefineEquiv.context_testBit
#print axioms JBIG2.Spec.RefineEquiv.refContext_testBit
#print axioms JBIG2.Spec.RefineEquiv.contextOf_testBit
#print axioms JBIG2.Spec.RefineEquiv.context_eq
#print axioms JBIG2.Spec.RefineEquiv.implicit_eq
#print axioms JBIG2.Spec.RefineEquiv.fastRow_sim
#print axioms JBIG2.Spec.RefineEquiv.rowLoop_sim
#print axioms JBIG2.Spec.RefineEquiv.c8_refine_fast_rel
#print axioms JBIG2.Spec.RefineEquiv.c8_refine_fast_eq
#print axioms JBIG2.Spec.RefineEquiv.c8_refine_fast_some
#print axioms JBIG2.Spec.RefineEquiv.contextCount_toSpec
#print axioms JBIG2.Spec.RefineEquiv.c8_decodeRegion
#print axioms JBIG2.Spec.RefineEquiv.c8_decodeRegion_complete

-- wave 19: JBIG2Spec/Text.lean
#print axioms JBIG2.Spec.Text.instanceBitmap_id_lt
#print axioms JBIG2.Spec.Text.instanceBitmap_noRefine
#print axioms JBIG2.Spec.Text.instanceStep_spec
#print axioms JBIG2.Spec.Text.startStrip_spec
#print axioms JBIG2.Spec.Text.stripLoop_spec
#print axioms JBIG2.Spec.Text.decodeLoop_spec
#print axioms JBIG2.Spec.Text.decode_dims
#print axioms JBIG2.Spec.Text.decodeArith_dims
#print axioms JBIG2.Spec.Text.decodeHuffman_dims

-- wave 20: JBIG2Spec/SymbolDict.lean
#print axioms JBIG2.Spec.SymbolDict.le_two_pow_ceilLog2
#print axioms JBIG2.Spec.SymbolDict.decode_exported_length
#print axioms JBIG2.Spec.SymbolDict.symbolBitmap_dims
#print axioms JBIG2.Spec.SymbolDict.classLoop_spec
#print axioms JBIG2.Spec.SymbolDict.splitColumns_dims
#print axioms JBIG2.Spec.SymbolDict.finishClass_dims
#print axioms JBIG2.Spec.SymbolDict.heightLoop_spec
#print axioms JBIG2.Spec.SymbolDict.decode_newSymbols
#print axioms JBIG2.Spec.SymbolDict.arithSource_sized
#print axioms JBIG2.Spec.SymbolDict.mmr_decode_height
#print axioms JBIG2.Spec.SymbolDict.huffCollective_height
#print axioms JBIG2.Spec.SymbolDict.huffSource_sized
#print axioms JBIG2.Spec.SymbolDict.decodeArith_exported_length
#print axioms JBIG2.Spec.SymbolDict.decodeArith_newSymbols
#print axioms JBIG2.Spec.SymbolDict.decodeHuffman_exported_length
#print axioms JBIG2.Spec.SymbolDict.decodeHuffman_newSymbols

-- wave 20: JBIG2/Text.lean
#print axioms JBIG2.Text.Params.toSpec_ofHeader
#print axioms JBIG2.Text.refineContextCount_noRefine
#print axioms JBIG2.Text.refineContextCount_toSpec
#print axioms JBIG2.Text.strips_eq_one_iff
#print axioms JBIG2.Text.checkCodeLen_ok_iff
#print axioms JBIG2.Text.instanceBitmap_id_lt
#print axioms JBIG2.Text.instanceStep_spec
#print axioms JBIG2.Text.startStrip_spec
#print axioms JBIG2.Text.stripLoop_spec
#print axioms JBIG2.Text.decodeLoop_spec
#print axioms JBIG2.Text.decode_dims

-- wave 22: JBIG2Spec/TextEquiv.lean (C9 text, arithmetic, no refinement)
#print axioms JBIG2.Spec.TextEquiv.ERel.mono
#print axioms JBIG2.Spec.TextEquiv.ERel.error_iff
#print axioms JBIG2.Spec.TextEquiv.ERel.of_some
#print axioms JBIG2.Spec.TextEquiv.ERel.of_ok
#print axioms JBIG2.Spec.TextEquiv.value_sim
#print axioms JBIG2.Spec.TextEquiv.readCurT_sim
#print axioms JBIG2.Spec.TextEquiv.instanceBitmap_noRefine
#print axioms JBIG2.Spec.TextEquiv.symbols_toSpec
#print axioms JBIG2.Spec.TextEquiv.instanceBitmap_sim
#print axioms JBIG2.Spec.TextEquiv.place_toSpec
#print axioms JBIG2.Spec.TextEquiv.instanceStep_sim
#print axioms JBIG2.Spec.TextEquiv.startStrip_sim
#print axioms JBIG2.Spec.TextEquiv.stripLoop_sim
#print axioms JBIG2.Spec.TextEquiv.initLoop_toSpec
#print axioms JBIG2.Spec.TextEquiv.decodeLoop_sim
#print axioms JBIG2.Spec.TextEquiv.decodeWith_sim
#print axioms JBIG2.Spec.TextEquiv.arith_sim
#print axioms JBIG2.Spec.TextEquiv.c9_text_fast_rel
#print axioms JBIG2.Spec.TextEquiv.c9_text_fast_eq
#print axioms JBIG2.Spec.TextEquiv.c9_text_error_iff
#print axioms JBIG2.Spec.TextEquiv.c9_text_fast_some
#print axioms JBIG2.Spec.TextEquiv.c9_text_complete
#print axioms JBIG2.Spec.TextEquiv.freshContexts_noRefine
#print axioms JBIG2.Spec.TextEquiv.layoutRel_region
#print axioms JBIG2.Spec.TextEquiv.c9_decodeRegion
#print axioms JBIG2.Spec.TextEquiv.c9_decodeRegion_complete

-- wave 22: JBIG2Spec/PatternDict, GrayScale, Halftone (6.1)
#print axioms JBIG2.Spec.GrayScale.le_two_pow_ceilLog2
#print axioms JBIG2.Spec.GrayScale.atPixels_eq_nominal
#print axioms JBIG2.Spec.GrayScale.arithPlanes_length
#print axioms JBIG2.Spec.GrayScale.mmrPlanes_length
#print axioms JBIG2.Spec.GrayScale.codedPlanes_length
#print axioms JBIG2.Spec.GrayScale.ungray_length
#print axioms JBIG2.Spec.GrayScale.value_lt
#print axioms JBIG2.Spec.GrayScale.decode_dims
#print axioms JBIG2.Spec.GrayScale.decode_lt
#print axioms JBIG2.Spec.Halftone.skipMask_dims
#print axioms JBIG2.Spec.Halftone.combine_dims
#print axioms JBIG2.Spec.Halftone.renderRow_dims
#print axioms JBIG2.Spec.Halftone.renderRows_dims
#print axioms JBIG2.Spec.Halftone.decode_dims
#print axioms JBIG2.Spec.Halftone.not_outside
#print axioms JBIG2.Spec.PatternDict.atPixels_admissible
#print axioms JBIG2.Spec.PatternDict.genericParams_valid
#print axioms JBIG2.Spec.PatternDict.cut_dims
#print axioms JBIG2.Spec.PatternDict.decode_length
#print axioms JBIG2.Spec.PatternDict.decode_dims
#print axioms JBIG2.Spec.PatternDict.get_cut

-- wave 22: JBIG2/SymbolDict.lean
#print axioms JBIG2.SymbolDict.Params.toSpec_ofHeader
#print axioms JBIG2.SymbolDict.Params.total_toSpec
#print axioms JBIG2.SymbolDict.Params.codeLen_toSpec
#print axioms JBIG2.SymbolDict.refineContextCount_toSpec
#print axioms JBIG2.SymbolDict.genericContextCount_toSpec
#print axioms JBIG2.SymbolDict.refineContextCount_noRefAgg
#print axioms JBIG2.SymbolDict.aggParams_refineContextCount
#print axioms JBIG2.SymbolDict.finish_exported_size
#print axioms JBIG2.SymbolDict.decode_exported_size

-- wave 22: JBIG2Spec/TextRoundTrip.lean (5.5a)
#print axioms JBIG2.Spec.TextRoundTrip.value_of
#print axioms JBIG2.Spec.TextRoundTrip.instanceBitmap_items
#print axioms JBIG2.Spec.TextRoundTrip.instanceStep_items
#print axioms JBIG2.Spec.TextRoundTrip.startStrip_items
#print axioms JBIG2.Spec.TextRoundTrip.stripLoop_rest
#print axioms JBIG2.Spec.TextRoundTrip.stripLoop_strips
#print axioms JBIG2.Spec.TextRoundTrip.decodeLoop_items
#print axioms JBIG2.Spec.TextRoundTrip.decode_items
#print axioms JBIG2.Spec.TextRoundTrip.Frame.refl
#print axioms JBIG2.Spec.TextRoundTrip.Frame.trans
#print axioms JBIG2.Spec.TextRoundTrip.SRel.frame
#print axioms JBIG2.Spec.TextRoundTrip.SRel.put
#print axioms JBIG2.Spec.TextRoundTrip.decode_slice
#print axioms JBIG2.Spec.TextRoundTrip.decodeMany_slice
#print axioms JBIG2.Spec.TextRoundTrip.label_asks
#print axioms JBIG2.Spec.TextRoundTrip.run_slice
#print axioms JBIG2.Spec.TextRoundTrip.validate_template
#print axioms JBIG2.Spec.TextRoundTrip.pixelPairs_lt
#print axioms JBIG2.Spec.TextRoundTrip.rowPairs_lt
#print axioms JBIG2.Spec.TextRoundTrip.encode_lt
#print axioms JBIG2.Spec.TextRoundTrip.contextCount_le
#print axioms JBIG2.Spec.TextRoundTrip.serves_arith
#print axioms JBIG2.Spec.TextRoundTrip.layout_fresh
#print axioms JBIG2.Spec.TextRoundTrip.refine_fresh
#print axioms JBIG2.Spec.TextRoundTrip.intOk_iff
#print axioms JBIG2.Spec.TextRoundTrip.valid_iff
#print axioms JBIG2.Spec.TextRoundTrip.instOk_iff
#print axioms JBIG2.Spec.TextRoundTrip.refOk_some
#print axioms JBIG2.Spec.TextRoundTrip.planOk_of_valid
#print axioms JBIG2.Spec.TextRoundTrip.items_ok
#print axioms JBIG2.Spec.TextRoundTrip.decodeArith_encode
#print axioms JBIG2.Spec.TextRoundTrip.text_roundTrip

-- wave 23: JBIG2Spec/SymbolDictEquiv.lean (C9 symbol dictionaries)
#print axioms JBIG2.Spec.SymbolDictEquiv.BRel.toERel
#print axioms JBIG2.Spec.SymbolDictEquiv.regs_swap
#print axioms JBIG2.Spec.SymbolDictEquiv.rel_swapIn
#print axioms JBIG2.Spec.SymbolDictEquiv.regs_swapOut
#print axioms JBIG2.Spec.SymbolDictEquiv.layoutRel_of
#print axioms JBIG2.Spec.SymbolDictEquiv.checkSymbol_ok_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.symOk_none
#print axioms JBIG2.Spec.SymbolDictEquiv.symOk_some
#print axioms JBIG2.Spec.SymbolDictEquiv.checkWork_ok_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.checkAdd_ok_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.sizesOk_none
#print axioms JBIG2.Spec.SymbolDictEquiv.sizesOk_of
#print axioms JBIG2.Spec.SymbolDictEquiv.classWork_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.spec_addSymbol_ws
#print axioms JBIG2.Spec.SymbolDictEquiv.spec_classLoop_prefix
#print axioms JBIG2.Spec.SymbolDictEquiv.value_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.addSymbol_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.classLoop_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.spec_heightLoop_prefix
#print axioms JBIG2.Spec.SymbolDictEquiv.loopRel_addClass
#print axioms JBIG2.Spec.SymbolDictEquiv.heightLoop_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.flagIdx_append
#print axioms JBIG2.Spec.SymbolDictEquiv.flagIdx_replicate
#print axioms JBIG2.Spec.SymbolDictEquiv.pushRange_toList
#print axioms JBIG2.Spec.SymbolDictEquiv.selectExported_flagIdx
#print axioms JBIG2.Spec.SymbolDictEquiv.exportLoop_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.newSymbols_toSpec
#print axioms JBIG2.Spec.SymbolDictEquiv.finish_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.decode_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.arith_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_fast_brel
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_fast_rel
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_fast_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_error_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_fast_some
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_complete_limits
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_complete
#print axioms JBIG2.Spec.SymbolDictEquiv.checkDict_codeLen
#print axioms JBIG2.Spec.SymbolDictEquiv.fresh_rel
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_decodeRegion
#print axioms JBIG2.Spec.SymbolDictEquiv.c9_symbolDict_decodeRegion_complete

-- wave 23: JBIG2Spec/SymbolDictRoundTrip.lean (5.5b)
#print axioms JBIG2.Spec.SymbolDictRoundTrip.value_of
#print axioms JBIG2.Spec.SymbolDictRoundTrip.symbolBitmap_items
#print axioms JBIG2.Spec.SymbolDictRoundTrip.classLoop_items
#print axioms JBIG2.Spec.SymbolDictRoundTrip.heightLoop_items
#print axioms JBIG2.Spec.SymbolDictRoundTrip.exportLoop_items
#print axioms JBIG2.Spec.SymbolDictRoundTrip.classes_length_le
#print axioms JBIG2.Spec.SymbolDictRoundTrip.decode_items
#print axioms JBIG2.Spec.SymbolDictRoundTrip.generic_validate_offsets
#print axioms JBIG2.Spec.SymbolDictRoundTrip.generic_pixelPairs_lt
#print axioms JBIG2.Spec.SymbolDictRoundTrip.generic_rowPairs_lt
#print axioms JBIG2.Spec.SymbolDictRoundTrip.generic_encode_lt
#print axioms JBIG2.Spec.SymbolDictRoundTrip.generic_contextCount
#print axioms JBIG2.Spec.SymbolDictRoundTrip.serves_arith
#print axioms JBIG2.Spec.SymbolDictRoundTrip.fresh_refine
#print axioms JBIG2.Spec.SymbolDictRoundTrip.fresh_layout
#print axioms JBIG2.Spec.SymbolDictRoundTrip.fresh_generic
#print axioms JBIG2.Spec.SymbolDictRoundTrip.wf_iff
#print axioms JBIG2.Spec.SymbolDictRoundTrip.refine_contextCount_le
#print axioms JBIG2.Spec.SymbolDictRoundTrip.symItems_ok
#print axioms JBIG2.Spec.SymbolDictRoundTrip.symsItems_ok
#print axioms JBIG2.Spec.SymbolDictRoundTrip.classesItems_ok
#print axioms JBIG2.Spec.SymbolDictRoundTrip.noAggregate_of_direct
#print axioms JBIG2.Spec.SymbolDictRoundTrip.valid_iff
#print axioms JBIG2.Spec.SymbolDictRoundTrip.decodeArith_encode
#print axioms JBIG2.Spec.SymbolDictRoundTrip.symbolDict_roundTrip_noAggregate
#print axioms JBIG2.Spec.SymbolDictRoundTrip.symbolDict_roundTrip

-- wave 23: JBIG2/PatternDict.lean, JBIG2/Halftone.lean (6.2)
#print axioms JBIG2.GrayScale.genericParams_toSpec
#print axioms JBIG2.GrayScale.arithPlanes_length
#print axioms JBIG2.GrayScale.mmrPlanes_length
#print axioms JBIG2.GrayScale.ungray_length
#print axioms JBIG2.Halftone.paramsOf_eq
#print axioms JBIG2.PatternDict.genericParams_toSpec
#print axioms JBIG2.PatternDict.size_cutAll
#print axioms JBIG2.PatternDict.decode_size

-- wave 24: JBIG2Spec/HalftoneRoundTrip.lean (6.3)
#print axioms JBIG2.Spec.HalftoneRoundTrip.testBit_gray
#print axioms JBIG2.Spec.HalftoneRoundTrip.xorPlane_coded
#print axioms JBIG2.Spec.HalftoneRoundTrip.ungray_some
#print axioms JBIG2.Spec.HalftoneRoundTrip.ungray_codedPlanes
#print axioms JBIG2.Spec.HalftoneRoundTrip.value_truePlanes
#print axioms JBIG2.Spec.HalftoneRoundTrip.table_cell
#print axioms JBIG2.Spec.HalftoneRoundTrip.values_ungray
#print axioms JBIG2.Spec.HalftoneRoundTrip.arithPlanes_encode
#print axioms JBIG2.Spec.HalftoneRoundTrip.mmrPlanes_encode
#print axioms JBIG2.Spec.HalftoneRoundTrip.codedPlanes_props
#print axioms JBIG2.Spec.HalftoneRoundTrip.genericParams_valid
#print axioms JBIG2.Spec.HalftoneRoundTrip.grayScale_roundTrip
#print axioms JBIG2.Spec.HalftoneRoundTrip.zeroSkipped_ok
#print axioms JBIG2.Spec.HalftoneRoundTrip.halftone_roundTrip
#print axioms JBIG2.Spec.HalftoneRoundTrip.collectiveOf_width
#print axioms JBIG2.Spec.HalftoneRoundTrip.collectiveOf_height
#print axioms JBIG2.Spec.HalftoneRoundTrip.cut_collectiveOf
#print axioms JBIG2.Spec.HalftoneRoundTrip.patternDict_roundTrip

-- wave 24: JBIG2Spec/HalftoneEquiv.lean (C10)
#print axioms JBIG2.Spec.HalftoneEquiv.bRel_of_eRel
#print axioms JBIG2.Spec.HalftoneEquiv.bRel_error
#print axioms JBIG2.Spec.HalftoneEquiv.rd_segment
#print axioms JBIG2.Spec.HalftoneEquiv.remBits_segment
#print axioms JBIG2.Spec.HalftoneEquiv.checkBitmapSize_stage
#print axioms JBIG2.Spec.HalftoneEquiv.mmr_decode_dims
#print axioms JBIG2.Spec.HalftoneEquiv.dims_of_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.collective_rel
#print axioms JBIG2.Spec.HalftoneEquiv.cut_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.cutAll_toList
#print axioms JBIG2.Spec.HalftoneEquiv.c10_patternDict_fast_rel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_patternDict_fast_eq
#print axioms JBIG2.Spec.HalftoneEquiv.c10_patternDict_decodeRegion_brel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_patternDict_decodeRegion
#print axioms JBIG2.Spec.HalftoneEquiv.c10_patternDict_decodeRegion_complete
#print axioms JBIG2.Spec.HalftoneEquiv.patternDict_decodeRegion_dims
#print axioms JBIG2.Spec.HalftoneEquiv.arithPlanes_rel
#print axioms JBIG2.Spec.HalftoneEquiv.mmrPlanes_rel
#print axioms JBIG2.Spec.HalftoneEquiv.codedPlanes_rel
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_row_dims
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_row_get
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_rows_dims
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_rows_get
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_dims
#print axioms JBIG2.Spec.HalftoneEquiv.xorPlane_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.ungray_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.value_append
#print axioms JBIG2.Spec.HalftoneEquiv.foldl_value
#print axioms JBIG2.Spec.HalftoneEquiv.value_eq
#print axioms JBIG2.Spec.HalftoneEquiv.c10_grayScale_fast_rel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_grayScale_fast_eq
#print axioms JBIG2.Spec.HalftoneEquiv.skipMask_row_dims
#print axioms JBIG2.Spec.HalftoneEquiv.skipMask_row_get
#print axioms JBIG2.Spec.HalftoneEquiv.skipMask_rows_dims
#print axioms JBIG2.Spec.HalftoneEquiv.skipMask_rows_get
#print axioms JBIG2.Spec.HalftoneEquiv.skipMask_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.grayParams_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.getElem?_map_toSpec
#print axioms JBIG2.Spec.HalftoneEquiv.renderRow_rel
#print axioms JBIG2.Spec.HalftoneEquiv.renderRows_rel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_halftone_fast_rel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_halftone_fast_eq
#print axioms JBIG2.Spec.HalftoneEquiv.c10_halftone_decodeRegion_brel
#print axioms JBIG2.Spec.HalftoneEquiv.c10_halftone_decodeRegion
#print axioms JBIG2.Spec.HalftoneEquiv.c10_halftone_decodeRegion_complete
#print axioms JBIG2.Spec.HalftoneEquiv.c10_decodeRegions

-- Phase 7, task 7.1: the consumer API (JBIG2/Image.lean, JBIG2/Decode.lean)
#print axioms JBIG2.Bitmap.width_invert
#print axioms JBIG2.Bitmap.height_invert
#print axioms JBIG2.Page.checkDims_ok_iff
#print axioms JBIG2.decodeEmbedded
#print axioms JBIG2.decodeFile

-- Phase 8: conditional C11 and C9 text refinement
#print axioms JBIG2.decodeFile_fast
#print axioms JBIG2.decodeEmbedded_fast
#print axioms JBIG2.c11_file_of_stages
#print axioms JBIG2.c11_embedded_of_stages
#print axioms JBIG2.Spec.TextEquiv.Refinement.refineParams_toSpec
#print axioms JBIG2.Spec.TextEquiv.Refinement.instanceBitmap_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.instanceStep_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.startStrip_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.stripLoop_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.decodeLoop_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.decodeWith_sim
#print axioms JBIG2.Spec.TextEquiv.Refinement.decodeWith_checked
#print axioms JBIG2.Spec.TextEquiv.Refinement.decodeWith_noLimits
#print axioms JBIG2.Spec.TextEquiv.Refinement.decodeWith_ok

-- Phase 8: concrete text sources
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.layout_init
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.integer_sim
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.refine_sim
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.contextCount_le
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.arith_sim
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.c9_text_checked
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.c9_text_fast_rel
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.c9_text_fast_some
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.c9_decodeRegion_checked
#print axioms JBIG2.Spec.TextEquiv.Arithmetic.c9_decodeRegion
#print axioms JBIG2.Spec.TextEquiv.HuffRel.position
#print axioms JBIG2.Spec.TextEquiv.huffInt_sim
#print axioms JBIG2.Spec.TextEquiv.rawInt_sim
#print axioms JBIG2.Spec.TextEquiv.huffId_sim
#print axioms JBIG2.Spec.TextEquiv.huff_sim
#print axioms JBIG2.Spec.TextEquiv.c9_text_huffman_rel
#print axioms JBIG2.Spec.TextEquiv.c9_text_huffman_eq
#print axioms JBIG2.Spec.TextEquiv.decodeHuffman_of_sim

-- Wave 36
#print axioms JBIG2.Bitmap.toSpec_growTo
#print axioms JBIG2.Bitmap.toSpec_cropTo
#print axioms JBIG2.PageState.toSpec_new
#print axioms JBIG2.PageState.toSpec_ensureRows
#print axioms JBIG2.PageState.toSpec_placeRegion
#print axioms JBIG2.PageState.toSpec_endOfStripe
#print axioms JBIG2.PageState.toSpec_finish
#print axioms JBIG2.Spec.decodeGenericMMR_eq
#print axioms JBIG2.Spec.decodeGenericMQ_eq
#print axioms JBIG2.Spec.decodeRefineMQ_eq
#print axioms JBIG2.Spec.decodeGenericSegment_eq
#print axioms JBIG2.Spec.decodeRefineSegment_eq
#print axioms JBIG2.Spec.TextEquiv.bytesOfBits_segment
#print axioms JBIG2.Spec.TextEquiv.align_remBits
#print axioms JBIG2.Spec.TextEquiv.huffRefine_sim
#print axioms JBIG2.Spec.TextEquiv.huff_sim_refined
#print axioms JBIG2.Spec.TextEquiv.c9_text_huffman_refined
#print axioms JBIG2.Spec.TextEquiv.c9_text_huffman_some
#print axioms JBIG2.Spec.TextEquiv.c9_text_huffman_checked
#print axioms JBIG2.Spec.TextEquiv.c9_decodeRegionHuffman

-- Wave 37
#print axioms JBIG2.PatternDictionary.toSpec_bytes
#print axioms JBIG2.Spec.decodePatternDictSegment_eq
#print axioms JBIG2.Spec.decodeHalftoneSegment_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.bitAt_bitsAt
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.columns_toSpec
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.sumWidths_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.splitColumns_toSpec
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.splitColumns_all
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.checkCollective_ok_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.finishClass_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Columns.finishClass_unlimited
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.checkInstances_ok_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.checked_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.nested_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.arithSource_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.huffSource_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.aggParams_toSpec
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.SourceSim.checked_base
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.refineOne_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.refineOne_checked
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.symbolBitmap_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Symbol.symbolBitmap_noLimits

-- Wave 38
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.fresh_rel
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.contextCount_le
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.arith_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.collective_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.region_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Arithmetic.symbolBitmap_noLimits
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.fits_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.classLoop_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.heightLoop_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.decode_none
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.addSymbol_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.classLoop_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.heightLoop_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.decode_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Checked.decode_noLimits
#print axioms JBIG2.Spec.SymbolDictEquiv.Collective.uncompressed_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Collective.mmrCollective_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Collective.huffCollective_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Collective.collective_sim

-- Wave 39
#print axioms JBIG2.Bitmap.toSpec_bytes
#print axioms JBIG2.Spec.MQEquiv.CxRel.cxOf_eq
#print axioms JBIG2.SymbolContexts.toSpec_rel
#print axioms JBIG2.SymbolDictionary.toSpec_bytes
#print axioms JBIG2.Referred.toSpec_dicts
#print axioms JBIG2.Referred.toSpec_tables
#print axioms JBIG2.Referred.toSpec_numSymbols
#print axioms JBIG2.Referred.toSpec_symbols
#print axioms JBIG2.Control.Stored.toSpec_bytes
#print axioms JBIG2.Spec.Referred.symbols_length
#print axioms JBIG2.Spec.SymbolSegment.startContexts_eq
#print axioms JBIG2.Spec.SymbolSegment.retained_eq
#print axioms JBIG2.Spec.Control.collectInputs_eq
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.uniformTable_wellCoded
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.fastB1_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.fastB6_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.fastB8_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.fastB11_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.fastB15_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.symCodes_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Tables.aggTables_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.HuffmanSource.aggTables_toSpec
#print axioms JBIG2.Spec.SymbolDictEquiv.HuffmanSource.symbolId_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.HuffmanSource.source_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.HuffmanSource.collective_sim

-- Wave 40
#print axioms JBIG2.Spec.standardFast_eq
#print axioms JBIG2.Spec.standardFast_ok
#print axioms JBIG2.Spec.selectTable_eq
#print axioms JBIG2.Spec.selectTable_ok
#print axioms JBIG2.Spec.SymbolSegment.selectTables_eq
#print axioms JBIG2.Spec.SymbolSegment.selectTables_ok
#print axioms JBIG2.Spec.TextSegment.selectTables_eq
#print axioms JBIG2.Spec.TextSegment.selectTables_ok
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.decodeArith_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.decodeHuffman_sim
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.decodeArith_noLimits
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.decodeHuffman_noLimits
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.checkDict_iff
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.c9_decodeRegion
#print axioms JBIG2.Spec.SymbolDictEquiv.Region.c9_decodeRegionHuffman
#print axioms JBIG2.OrderedMap.map_empty
#print axioms JBIG2.OrderedMap.map_get?
#print axioms JBIG2.OrderedMap.map_insert
#print axioms JBIG2.OrderedMap.map_erase
#print axioms JBIG2.OrderedMap.map_filter
#print axioms JBIG2.OrderedMap.map_toList
#print axioms JBIG2.OrderedMap.map_toArray
#print axioms JBIG2.Control.State.toSpec_empty
#print axioms JBIG2.Control.State.toSpec_opened
#print axioms JBIG2.Control.State.toSpec_stored?
#print axioms JBIG2.Control.State.toSpec_table?
#print axioms JBIG2.Control.State.toSpec_page?
#print axioms JBIG2.Control.State.toSpec_openNew
#print axioms JBIG2.Control.State.toSpec_setPage
#print axioms JBIG2.Control.State.toSpec_close
#print axioms JBIG2.Control.State.toSpec_release
#print axioms JBIG2.Control.State.toSpec_releasePage
#print axioms JBIG2.Control.State.toSpec_put

-- Wave 41
#print axioms JBIG2.Control.qsort_map
#print axioms JBIG2.Control.toSpec_emitPage
#print axioms JBIG2.Control.toSpec_endPage
#print axioms JBIG2.Control.toSpec_openPage
#print axioms JBIG2.Control.toSpec_updatePage
#print axioms JBIG2.Control.toSpec_refineReference
#print axioms JBIG2.Control.toSpec_referredInputs
#print axioms JBIG2.Control.toSpec_referredPatterns
#print axioms JBIG2.Control.toSpec_releaseReferred
#print axioms JBIG2.Control.toSpec_emitAll
#print axioms JBIG2.Spec.SymbolSegment.extract_eq
#print axioms JBIG2.Spec.SymbolSegment.initial_rel
#print axioms JBIG2.Spec.SymbolSegment.runArith_eq
#print axioms JBIG2.Spec.SymbolSegment.runHuffman_eq
#print axioms JBIG2.Spec.SymbolSegment.checkDict_eq
#print axioms JBIG2.Spec.SymbolSegment.RunRel.toOption
#print axioms JBIG2.Spec.SymbolSegment.decodeArith_sim
#print axioms JBIG2.Spec.SymbolSegment.decodeHuffman_sim
#print axioms JBIG2.Spec.Huffman.decodeReader_eq
#print axioms JBIG2.Spec.Huffman.decodeNoOOB_eq
#print axioms JBIG2.Spec.TextSegment.indexTable_ok
#print axioms JBIG2.Spec.TextSegment.readSymLengths_eq
#print axioms JBIG2.Spec.TextSegment.readSymbolCodes_eq
#print axioms JBIG2.Spec.TextSegment.readSymbolCodes_ok
#print axioms JBIG2.Spec.TextSegment.readSymbolCodes_fast_ok

-- Wave 42
#print axioms JBIG2.Control.parseTable_eq
#print axioms JBIG2.Control.State.ValidCodes.initial
#print axioms JBIG2.Control.State.ValidCodes.inputs
#print axioms JBIG2.Control.step_sim
#print axioms JBIG2.Control.walkWith_sim
#print axioms JBIG2.Control.walk_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.step
#print axioms JBIG2.Spec.Diagnostic.Dict.read_step
#print axioms JBIG2.Spec.Diagnostic.Dict.value_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.refineOne_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.symbolBitmap_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.addSymbol_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.classLoop_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.finishClass_sim
#print axioms JBIG2.Spec.Diagnostic.Text.value_sim
#print axioms JBIG2.Spec.Diagnostic.Text.instanceBitmap_sim
#print axioms JBIG2.Spec.Diagnostic.Text.readCurT_sim
#print axioms JBIG2.Spec.Diagnostic.Text.instanceStep_sim
#print axioms JBIG2.Spec.Diagnostic.Text.startStrip_sim
#print axioms JBIG2.Spec.Diagnostic.Text.stripLoop_sim
#print axioms JBIG2.Spec.Diagnostic.Text.decodeLoop_sim
#print axioms JBIG2.Spec.Diagnostic.Text.decodeWith_sim

-- Wave 43
#print axioms JBIG2.Spec.Diagnostic.Dict.heightLoop_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.exportLoop_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.finish_sim
#print axioms JBIG2.Spec.Diagnostic.Dict.decode_sim
#print axioms JBIG2.Spec.Diagnostic.TextArith.refine_rel
#print axioms JBIG2.Spec.Diagnostic.TextArith.source_sim
#print axioms JBIG2.Spec.Diagnostic.TextArith.decode_sim
#print axioms JBIG2.Spec.Diagnostic.TextArith.region_sim
#print axioms JBIG2.Spec.Diagnostic.TextArith.region_eq
#print axioms JBIG2.Spec.Diagnostic.TextHuff.huffInt_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.rawInt_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.huffRefine_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.source_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.decodeWith_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.decodeHuffman_sim
#print axioms JBIG2.Spec.Diagnostic.TextHuff.region_eq

-- Wave 44
#print axioms JBIG2.Spec.decodeTextSegment_eq
#print axioms JBIG2.Spec.Diagnostic.DictArith.source_sim
#print axioms JBIG2.Spec.Diagnostic.DictArith.decode_sim
#print axioms JBIG2.Spec.Diagnostic.DictArith.run_eq
#print axioms JBIG2.Spec.Diagnostic.DictArith.decodeArith_eq
#print axioms JBIG2.Spec.Diagnostic.Collective.uncompressed_sim
#print axioms JBIG2.Spec.Diagnostic.Collective.mmrCollective_sim
#print axioms JBIG2.Spec.Diagnostic.Collective.huffCollective_sim
#print axioms JBIG2.Spec.Diagnostic.Collective.collective_sim

-- Wave 45
#print axioms JBIG2.Spec.Diagnostic.DictHuff.source_sim
#print axioms JBIG2.Spec.Diagnostic.DictHuff.decode_sim
#print axioms JBIG2.Spec.Diagnostic.DictHuff.run_eq
#print axioms JBIG2.Spec.Diagnostic.DictHuff.decodeHuffman_eq
#print axioms JBIG2.toSpec_orderPages
#print axioms JBIG2.c11_structure_of_payloads
#print axioms JBIG2.c11_file_of_payloads
#print axioms JBIG2.c11_embedded_of_payloads

-- Wave 46
#print axioms JBIG2.Spec.decodeSymbolSegment_eq
#print axioms JBIG2.Spec.c9_text_arithmetic
#print axioms JBIG2.Spec.c9_dictionary_arithmetic
#print axioms JBIG2.Spec.c9_text_huffman
#print axioms JBIG2.Spec.c9_dictionary_huffman

-- Wave 47
#print axioms JBIG2.Spec.Control.payloads_sim
#print axioms JBIG2.Spec.decodeStructure_eq_of_sim
#print axioms JBIG2.Spec.decodeFile_eq_of_sim
#print axioms JBIG2.Spec.decodeEmbedded_eq_of_sim

-- Wave 48
#print axioms JBIG2.c11_structure
#print axioms JBIG2.c11_file
#print axioms JBIG2.c11_embedded

-- Wave 49
#print axioms JBIG2.Encode.RoundTrip.dictionary_valid
#print axioms JBIG2.Encode.RoundTrip.dictionary_roundTrip
#print axioms JBIG2.Encode.RoundTrip.dictionaryHeader_wf
#print axioms JBIG2.Encode.RoundTrip.dictionary_checkDict
#print axioms JBIG2.Encode.RoundTrip.dictionary_budget
#print axioms JBIG2.Encode.RoundTrip.dictionary_region
#print axioms JBIG2.Encode.RoundTrip.dictionary_segment
#print axioms JBIG2.Encode.RoundTrip.dictionary_source
#print axioms JBIG2.Encode.RoundTrip.sourceBitmap_wf
#print axioms JBIG2.Encode.RoundTrip.width_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.height_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.get_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.apply_sourcePixel
#print axioms JBIG2.Encode.RoundTrip.apply_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.get_combine_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.combine_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.combine_packed_sourceBitmap
#print axioms JBIG2.Encode.RoundTrip.textData_eq
#print axioms JBIG2.Encode.RoundTrip.textPlan_valid
#print axioms JBIG2.Encode.RoundTrip.textPlan_compose
#print axioms JBIG2.Encode.RoundTrip.textPayload_roundTrip
#print axioms JBIG2.Encode.RoundTrip.textData_roundTrip

-- Wave 50
#print axioms JBIG2.Encode.RoundTrip.segment_of_rd
#print axioms JBIG2.Encode.RoundTrip.genericHeader_wf
#print axioms JBIG2.Encode.RoundTrip.genericCoded_roundTrip
#print axioms JBIG2.Encode.RoundTrip.generic_segment
#print axioms JBIG2.Encode.RoundTrip.generic_source
#print axioms JBIG2.Encode.RoundTrip.textHeader_wf
#print axioms JBIG2.Encode.RoundTrip.text_region
#print axioms JBIG2.Encode.RoundTrip.text_segment
#print axioms JBIG2.Encode.RoundTrip.text_source
#print axioms JBIG2.Encode.RoundTrip.readSegment_rd

-- Wave 51
#print axioms JBIG2.Encode.RoundTrip.DescribesAll.uncons
#print axioms JBIG2.Encode.RoundTrip.DescribesAll.eq_nil
#print axioms JBIG2.Encode.RoundTrip.seqLoop_rd
#print axioms JBIG2.Encode.RoundTrip.parseFile_sequential
#print axioms JBIG2.Encode.RoundTrip.parseFile_builder
#print axioms JBIG2.Encode.RoundTrip.parseEmbedded_main
#print axioms JBIG2.Encode.RoundTrip.pageFits_forSegment
#print axioms JBIG2.Encode.RoundTrip.initialPage_new
#print axioms JBIG2.Encode.RoundTrip.initialPage_new_forSegment
#print axioms JBIG2.Encode.RoundTrip.initialPage_bytes
#print axioms JBIG2.Encode.RoundTrip.initialPage_ensureRows
#print axioms JBIG2.Encode.RoundTrip.initialPage_regionOp
#print axioms JBIG2.Encode.RoundTrip.initialPage_placeRegion
#print axioms JBIG2.Encode.RoundTrip.paintedPage_bytes
#print axioms JBIG2.Encode.RoundTrip.paintedPage_unstriped
#print axioms JBIG2.Encode.RoundTrip.paintedPage_endOfStripe
#print axioms JBIG2.Encode.RoundTrip.paintedPage_complete
#print axioms JBIG2.Encode.RoundTrip.finalPage_height
#print axioms JBIG2.Encode.RoundTrip.finalPage_finish
#print axioms JBIG2.Encode.RoundTrip.finalPage_defaultPixel
#print axioms JBIG2.Encode.RoundTrip.pageInfo_wf
#print axioms JBIG2.Encode.RoundTrip.pageInfo_within
#print axioms JBIG2.Encode.RoundTrip.pageInfo_rd
#print axioms JBIG2.Encode.RoundTrip.endOfStripe_rd
#print axioms JBIG2.Encode.RoundTrip.endOfPage_rd
#print axioms JBIG2.Encode.RoundTrip.endOfFile_rd
#print axioms JBIG2.Encode.RoundTrip.pageInfo_check
#print axioms JBIG2.Encode.RoundTrip.pageInfo_step
#print axioms JBIG2.Encode.RoundTrip.pageInfo_budget
#print axioms JBIG2.Encode.RoundTrip.pageInfo_walk

-- Wave 52
#print axioms JBIG2.Encode.RoundTrip.encodeGeneric_shape
#print axioms JBIG2.Encode.RoundTrip.encodeSymbols_shape
#print axioms JBIG2.Encode.RoundTrip.goodSegment_mkHeader
#print axioms JBIG2.Encode.RoundTrip.goodSegment_nil
#print axioms JBIG2.Encode.RoundTrip.goodSegment_one
#print axioms JBIG2.Encode.RoundTrip.qsort_singleton
#print axioms JBIG2.Encode.RoundTrip.toList_insert_empty
#print axioms JBIG2.Encode.RoundTrip.toList_insert_singleton
#print axioms JBIG2.Encode.RoundTrip.get_singleton
#print axioms JBIG2.Encode.RoundTrip.toList_erase_singleton
#print axioms JBIG2.Encode.RoundTrip.openNew_singleton
#print axioms JBIG2.Encode.RoundTrip.page_singleton
#print axioms JBIG2.Encode.RoundTrip.setPage_singleton
#print axioms JBIG2.Encode.RoundTrip.emitAll_empty
#print axioms JBIG2.Encode.RoundTrip.emitAll_final
#print axioms JBIG2.Encode.RoundTrip.endPage_final
#print axioms JBIG2.Encode.RoundTrip.endPage_emitAll
#print axioms JBIG2.Encode.RoundTrip.emitted_pages

-- Wave 53
#print axioms JBIG2.Encode.RoundTrip.generic_framed
#print axioms JBIG2.Encode.RoundTrip.symbol_framed
#print axioms JBIG2.Encode.RoundTrip.parseFile_encodeGeneric
#print axioms JBIG2.Encode.RoundTrip.parseFile_encodeSymbols
#print axioms JBIG2.Encode.RoundTrip.parseEmbedded_encodeGeneric
#print axioms JBIG2.Encode.RoundTrip.parseEmbedded_encodeSymbols
#print axioms JBIG2.Encode.RoundTrip.generic_step
#print axioms JBIG2.Encode.RoundTrip.generic_walk
#print axioms JBIG2.Encode.RoundTrip.symbols_walk

-- Wave 54
#print axioms JBIG2.Encode.RoundTrip.walk_only
#print axioms JBIG2.Encode.RoundTrip.decodeStructure_only
#print axioms JBIG2.Encode.RoundTrip.embeddedPage_singleton
#print axioms JBIG2.Encode.RoundTrip.orderPages_singleton
#print axioms JBIG2.Encode.RoundTrip.orderPages_packed_singleton
#print axioms JBIG2.Encode.RoundTrip.step_writer
#print axioms JBIG2.Encode.RoundTrip.step_noRefs
#print axioms JBIG2.Encode.RoundTrip.loop_cons

-- Wave 55
#print axioms JBIG2.Encode.RoundTrip.local_assoc
#print axioms JBIG2.Encode.RoundTrip.infoNode_fields
#print axioms JBIG2.Encode.RoundTrip.checkHeader_local
#print axioms JBIG2.Encode.RoundTrip.step_info
#print axioms JBIG2.Encode.RoundTrip.pageInfoOf_zero
#print axioms JBIG2.Encode.RoundTrip.checkPage_open
#print axioms JBIG2.Encode.RoundTrip.step_generic
#print axioms JBIG2.Encode.RoundTrip.step_dictionary
#print axioms JBIG2.Encode.RoundTrip.loop_generic_start
#print axioms JBIG2.Encode.RoundTrip.loop_dictionary_start
#print axioms JBIG2.Encode.RoundTrip.loop_trailers
#print axioms JBIG2.Encode.RoundTrip.trailers_pages
#print axioms JBIG2.Encode.RoundTrip.trailers_walk
#print axioms JBIG2.Encode.RoundTrip.trailers_ordered

-- Wave 56
#print axioms JBIG2.Encode.RoundTrip.step_text
#print axioms JBIG2.Encode.RoundTrip.loop_symbols_start
#print axioms JBIG2.Encode.RoundTrip.generic_trailerPrefix
#print axioms JBIG2.Encode.RoundTrip.symbols_trailerPrefix
#print axioms JBIG2.Encode.RoundTrip.generic_structure
#print axioms JBIG2.Encode.RoundTrip.symbols_structure

-- Wave 57
#print axioms JBIG2.Encode.RoundTrip.generic_validate
#print axioms JBIG2.Encode.RoundTrip.symbols_validate

-- Wave 58
#print axioms JBIG2.c12_generic_file
#print axioms JBIG2.c12_generic_embedded
#print axioms JBIG2.c12_symbols_file
#print axioms JBIG2.c12_symbols_embedded
#print axioms JBIG2.Spec.Mmr.decodeTerminated_decode
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_fast_eq_terminated
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_spec_roundTrip_tail_terminated
#print axioms JBIG2.Spec.MmrEquiv.c7_mmr_roundTrip_terminated

-- Wave 62
#print axioms JBIG2.EmbeddedOrder.sort_ordered
#print axioms JBIG2.EmbeddedOrder.sort_perm
#print axioms JBIG2.EmbeddedOrder.sort_stable
#print axioms JBIG2.EmbeddedOrder.sort_eq_self
#print axioms JBIG2.ParsedFile.orderEmbedded_ordered
#print axioms JBIG2.ParsedFile.orderEmbedded_perm
#print axioms JBIG2.ParsedFile.orderEmbedded_eq_self
#print axioms JBIG2.ParsedFile.orderEmbedded_of_increasing
#print axioms JBIG2.ParsedFile.orderEmbedded_spec

-- Wave 63
#print axioms JBIG2.Encode.RoundTrip.DescribesAll.numbers
#print axioms JBIG2.Encode.RoundTrip.DescribesAll.increasing
#print axioms JBIG2.Encode.RoundTrip.generic_increasing
#print axioms JBIG2.Encode.RoundTrip.symbols_increasing
#print axioms JBIG2.Encode.RoundTrip.generic_orderEmbedded
#print axioms JBIG2.Encode.RoundTrip.symbols_orderEmbedded
#print axioms JBIG2.Resources.check_error_iff
#print axioms JBIG2.Resources.segment_work
#print axioms JBIG2.Resources.Dims.shrink
#print axioms JBIG2.Resources.dims_forSegment
#print axioms JBIG2.Resources.check_ok
#print axioms JBIG2.Resources.check_size_error_iff
#print axioms JBIG2.Resources.SizeFailure.exceeded
#print axioms JBIG2.Resources.new_error_iff
#print axioms JBIG2.Resources.Dims.bytes
#print axioms JBIG2.Resources.Fits.bytes
#print axioms JBIG2.Resources.Dims.alloc
#print axioms JBIG2.Resources.new_ok
#print axioms JBIG2.Resources.grow_size
#print axioms JBIG2.Resources.Fits.grow
#print axioms JBIG2.Resources.crop_size
#print axioms JBIG2.Resources.Fits.crop
#print axioms JBIG2.Resources.Fits.set
#print axioms JBIG2.Resources.Fits.row
#print axioms JBIG2.Resources.Fits.rows
#print axioms JBIG2.Resources.combine_eq_loop
#print axioms JBIG2.Resources.combine_bounds
#print axioms JBIG2.Resources.Fits.combine
#print axioms JBIG2.Resources.Fits.combine_work
#print axioms JBIG2.Resources.pbm_size
#print axioms JBIG2.Resources.page_new
#print axioms JBIG2.Resources.ensure_error_iff
#print axioms JBIG2.Resources.ensure_ok
#print axioms JBIG2.Resources.finish_bounds
#print axioms JBIG2.Spec.pageArea_eq

-- Wave 64
#print axioms JBIG2.Resources.init_cx
#print axioms JBIG2.Resources.ofReader_fresh_size
#print axioms JBIG2.Resources.decode_size
#print axioms JBIG2.Resources.step_size
#print axioms JBIG2.Resources.renormS_work
#print axioms JBIG2.Resources.step_work
#print axioms JBIG2.Resources.Decisions.bounds
#print axioms JBIG2.Resources.readBits_trace
#print axioms JBIG2.Resources.selectRange_trace
#print axioms JBIG2.Resources.decodeIAx_trace
#print axioms JBIG2.Resources.iaidLoop_trace
#print axioms JBIG2.Resources.decodeIAID_trace
#print axioms JBIG2.Resources.decodeIAx_size
#print axioms JBIG2.Resources.decodeIAID_size
#print axioms JBIG2.Resources.checkCodeLen_iff
#print axioms JBIG2.Resources.ceilLog2_slots
#print axioms JBIG2.Resources.checkDict_iff
#print axioms JBIG2.Resources.checkDict_codeFits
#print axioms JBIG2.Resources.CodeFits.intSize
#print axioms JBIG2.Resources.CodeFits.freshSize
#print axioms JBIG2.Resources.CodeFits.work
#print axioms JBIG2.Resources.text_refine_count
#print axioms JBIG2.Resources.text_context_bound
#print axioms JBIG2.Resources.dict_refine_count
#print axioms JBIG2.Resources.dict_generic_count
#print axioms JBIG2.Resources.dict_context_bound
#print axioms JBIG2.Resources.dict_append_bound
#print axioms JBIG2.Resources.renormS_fuel
#print axioms JBIG2.Resources.Decisions.prefix
#print axioms JBIG2.Resources.text_segment_intSize
#print axioms JBIG2.Resources.PackedRun.idle
#print axioms JBIG2.Resources.PackedRun.tick
#print axioms JBIG2.Resources.PackedRun.seq
#print axioms JBIG2.Resources.PackedRun.weaken
#print axioms JBIG2.Resources.PackedRun.storage
#print axioms JBIG2.Resources.PackedRun.decisions
#print axioms JBIG2.Resources.generic_context_count
#print axioms JBIG2.Resources.generic_offsets
#print axioms JBIG2.Resources.generic_at_bound
#print axioms JBIG2.Resources.generic_copy
#print axioms JBIG2.Resources.generic_general
#print axioms JBIG2.Resources.generic_fast
#print axioms JBIG2.Resources.generic_rows
#print axioms JBIG2.Resources.Dims.ticks
#print axioms JBIG2.Resources.generic_context_scan
#print axioms JBIG2.Resources.generic_run
#print axioms JBIG2.Resources.generic_invalid
#print axioms JBIG2.Resources.generic_fits
#print axioms JBIG2.Resources.generic_start_size
#print axioms JBIG2.Resources.generic_error_iff
#print axioms JBIG2.Resources.generic_region_ok
#print axioms JBIG2.Resources.meteredGeneric_eq
#print axioms JBIG2.Resources.generic_metered

-- Wave 65
#print axioms JBIG2.Resources.refine_context_count
#print axioms JBIG2.Resources.refine_offsets
#print axioms JBIG2.Resources.refine_at_bound
#print axioms JBIG2.Resources.refine_context_scan
#print axioms JBIG2.Resources.refine_general
#print axioms JBIG2.Resources.refine_fast
#print axioms JBIG2.Resources.meteredRefine_eq
#print axioms JBIG2.Resources.refine_metered
#print axioms JBIG2.Resources.refine_invalid
#print axioms JBIG2.Resources.refine_fits
#print axioms JBIG2.Resources.refine_error_iff
#print axioms JBIG2.Resources.refine_region_ok
#print axioms JBIG2.Resources.meteredArea_eq
#print axioms JBIG2.Resources.pageArea_bounds
#print axioms JBIG2.Resources.refine_segment_eq
#print axioms JBIG2.Resources.refine_prepare_error_iff
#print axioms JBIG2.Resources.refine_prepare_ok
#print axioms JBIG2.Resources.refine_segment_resources
#print axioms JBIG2.Resources.refine_segment_ok
#print axioms JBIG2.Resources.changesOf_bound
#print axioms JBIG2.Resources.firstAbove_bound
#print axioms JBIG2.Resources.refB1B2_bound
#print axioms JBIG2.Resources.paint_bound
#print axioms JBIG2.Resources.readCode_bound
#print axioms JBIG2.Resources.mode_bound
#print axioms JBIG2.Resources.runCode_bound
#print axioms JBIG2.Resources.readRun_bound
#print axioms JBIG2.Resources.run_input_bound

-- Wave 66
#print axioms JBIG2.Resources.mmr_row_bound
#print axioms JBIG2.Resources.mmr_rows_bound
#print axioms JBIG2.Resources.meteredMmr_eq
#print axioms JBIG2.Resources.mmr_oversize
#print axioms JBIG2.Resources.mmr_bound
#print axioms JBIG2.Resources.mmr_segment_work
#print axioms JBIG2.Resources.huff_fuel
#print axioms JBIG2.Resources.meteredAt_eq
#print axioms JBIG2.Resources.assignAt_bound
#print axioms JBIG2.Resources.meteredLoop_bounds
#print axioms JBIG2.Resources.passCells_eq
#print axioms JBIG2.Resources.meteredPrefix_bounds
#print axioms JBIG2.Resources.meteredFinish_bounds
#print axioms JBIG2.Resources.meteredAssign_bounds
#print axioms JBIG2.Resources.assignment_cells
#print axioms JBIG2.Resources.huff_self_ceiling
#print axioms JBIG2.Resources.meteredAssign_eq
#print axioms JBIG2.Resources.assigned_line
#print axioms JBIG2.Resources.HuffFields.coded
#print axioms JBIG2.Resources.user_fields
#print axioms JBIG2.Resources.user_assignment

-- Wave 67
#print axioms JBIG2.Resources.readRefs_bound
#print axioms JBIG2.Resources.readRetention_bound
#print axioms JBIG2.Resources.meteredCount_eq
#print axioms JBIG2.Resources.readCount_bound
#print axioms JBIG2.Resources.readCount_limit
#print axioms JBIG2.Resources.meteredHeader_eq
#print axioms JBIG2.Resources.parseHeader_bound
#print axioms JBIG2.Resources.header_excess
#print axioms JBIG2.Resources.parseHeader_limit
#print axioms JBIG2.Resources.huff_slots
#print axioms JBIG2.Resources.HuffFields.fast
#print axioms JBIG2.Resources.FastBound.storage
#print axioms JBIG2.Resources.meteredFill_eq
#print axioms JBIG2.Resources.huff_fill_end
#print axioms JBIG2.Resources.meteredEntries_eq
#print axioms JBIG2.Resources.FastBound.bits
#print axioms JBIG2.Resources.meteredFast_eq
#print axioms JBIG2.Resources.meteredTable_eq
#print axioms JBIG2.Resources.meteredPeek_eq
#print axioms JBIG2.Resources.meteredRead_aux
#print axioms JBIG2.Resources.meteredRead_eq
#print axioms JBIG2.Resources.meteredHit_eq
#print axioms JBIG2.Resources.meteredFind_eq
#print axioms JBIG2.Resources.hit_advance
#print axioms JBIG2.Resources.FastBound.decode
#print axioms JBIG2.Resources.FastBound.decodeNoOOB

-- Wave 68
#print axioms JBIG2.Resources.scanEnd_bound
#print axioms JBIG2.Resources.meteredUnknown_eq
#print axioms JBIG2.Resources.unknownLength_bound
#print axioms JBIG2.Resources.dataLengthAt_bound
#print axioms JBIG2.Resources.meteredData_eq
#print axioms JBIG2.Resources.readData_bound
#print axioms JBIG2.Resources.parseHeader_offset
#print axioms JBIG2.Resources.meteredSegment_eq
#print axioms JBIG2.Resources.readSegment_bound
#print axioms JBIG2.Resources.SegmentSpan.fits
#print axioms JBIG2.Resources.SegmentSpan.reader
#print axioms JBIG2.Resources.meteredNormals_eq
#print axioms JBIG2.Resources.meteredUserLines_eq
#print axioms JBIG2.Resources.meteredCodeHeader_eq
#print axioms JBIG2.Resources.meteredCodeTable_eq
#print axioms JBIG2.Resources.user_decode
#print axioms JBIG2.Resources.standard_fields
#print axioms JBIG2.Resources.meteredStandard_eq
#print axioms JBIG2.Resources.meteredStandards_eq
#print axioms JBIG2.Resources.standard_fast
#print axioms JBIG2.Resources.standard_decode
#print axioms JBIG2.Resources.normal_increment

-- Wave 69
#print axioms JBIG2.Resources.meteredSeq_eq
#print axioms JBIG2.Resources.seqLoop_bound
#print axioms JBIG2.Resources.meteredHeaders_eq
#print axioms JBIG2.Resources.headerLoop_bound
#print axioms JBIG2.Resources.meteredPayloads_eq
#print axioms JBIG2.Resources.dataLoop_bound
#print axioms JBIG2.Resources.meteredOrganised_eq
#print axioms JBIG2.Resources.organised_bound
#print axioms JBIG2.Resources.parseFile_bound
#print axioms JBIG2.Resources.parseEmbedded_bound
#print axioms JBIG2.Resources.SegmentsFit.retained
#print axioms JBIG2.Resources.index_fields
#print axioms JBIG2.Resources.meteredIndex_eq
#print axioms JBIG2.Resources.meteredRunLengths_eq
#print axioms JBIG2.Resources.meteredExpansion_bound
#print axioms JBIG2.Resources.meteredRunStep_bound
#print axioms JBIG2.Resources.meteredSymLengths_eq
#print axioms JBIG2.Resources.meteredSymLengths_bound
#print axioms JBIG2.Resources.meteredSymbolCodes_eq
#print axioms JBIG2.Resources.text_symbol_codes
#print axioms JBIG2.Resources.meteredUniform_eq
#print axioms JBIG2.Resources.meteredAggCodes_eq
#print axioms JBIG2.decodeGenericFlags_effective
#print axioms JBIG2.Generic.Params.ofHeader_template

-- Wave 70
#print axioms JBIG2.Resources.gray_bpp
#print axioms JBIG2.Resources.Planes.bytes
#print axioms JBIG2.Resources.xorPlane_bound
#print axioms JBIG2.Resources.ungray_bound
#print axioms JBIG2.Resources.gray_at_bound
#print axioms JBIG2.Resources.meteredArithPlanes_eq
#print axioms JBIG2.Resources.arithPlanes_bound
#print axioms JBIG2.Resources.meteredMmrPlanes_eq
#print axioms JBIG2.Resources.mmrPlanes_bound
#print axioms JBIG2.Resources.meteredCoded_eq
#print axioms JBIG2.Resources.codedPlanes_bound
#print axioms JBIG2.Resources.gray_bound
#print axioms JBIG2.Resources.GrayBound.value
#print axioms JBIG2.Resources.pattern_packed
#print axioms JBIG2.Resources.pattern_cut_shape
#print axioms JBIG2.Resources.cutCost_bound
#print axioms JBIG2.Resources.meteredCuts_eq
#print axioms JBIG2.Resources.cutAll_storage
#print axioms JBIG2.Resources.meteredCollective_eq
#print axioms JBIG2.Resources.pattern_result
#print axioms JBIG2.Resources.meteredPatterns_eq
#print axioms JBIG2.Resources.pattern_bound
#print axioms JBIG2.Resources.pattern_collective_size
#print axioms JBIG2.Resources.PatternBound.area

-- Wave 71
#print axioms JBIG2.Resources.readU32s_bound
#print axioms JBIG2.Resources.meteredProfiles_eq
#print axioms JBIG2.Resources.parseProfiles_error
#print axioms JBIG2.Resources.parseProfiles_bound
#print axioms JBIG2.Resources.parseExtension_bound
#print axioms JBIG2.Resources.readATs_bound
#print axioms JBIG2.Resources.symbolHeader_bound
#print axioms JBIG2.Resources.textHeader_bound
#print axioms JBIG2.Resources.genericHeader_bound
#print axioms JBIG2.Resources.refineHeader_bound
#print axioms JBIG2.Resources.meteredSkipRows_eq
#print axioms JBIG2.Resources.meteredSkip_eq
#print axioms JBIG2.Resources.placement_bound
#print axioms JBIG2.Resources.meteredRenderRow_eq
#print axioms JBIG2.Resources.meteredRender_eq
#print axioms JBIG2.Resources.PatternBound.uniform
#print axioms JBIG2.Resources.meteredHalftone_eq
#print axioms JBIG2.Resources.meteredHTRegion_eq
#print axioms JBIG2.Resources.halftone_grid
#print axioms JBIG2.Resources.HalftoneRun.total
#print axioms JBIG2.Resources.halftone_bound
