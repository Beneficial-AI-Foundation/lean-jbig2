import JBIG2.Huffman

/-!
# C4, first half: the table-driven Huffman decoder equals B.4 (Plan.md §4 C4, §5.1)

`JBIG2.Huffman.FastTable.decode` (lookup table over the byte-backed `BitReader`) against
`JBIG2.Spec.Huffman.decode` (bit-by-bit B.4 over a `List Bool`), linked through
`BitReader.remBits` (`JBIG2/Bytes.lean`).

* `c4_huffman_fast_rel`: for every table `t` accepted by B.3 (`assignCodes t = some cs`) and
  every bit reader `b`, if the specification decodes `(v, rest)` from `b.remBits`, the fast
  decoder returns `v` and a reader whose remaining bits are `rest` (same buffer, end and
  stage); if the specification returns `none`, the fast decoder returns an error.
* `c4_huffman_fast_eq` (headline): the same as one equation,
  `(fast b).toOption.map (value, remaining bits) = Spec.Huffman.decode cs b.remBits`.
* `FastTable.decode_rel`: the general form, for any lookup table whose codes are
  `WellCoded` (prefix-free, every code 1–255 bits); `assignCodes_wellCoded`: B.3's output is.

The proof: every hit of the lookup table, and of the slow fallback, names a line whose code is
the first `n` bits of the zero-padded remaining bits (`HitOK`, from the proof field
`entries_ok` / `nums_eq`); with a prefix code that line is the one B.4 finds
(`decode_of_mem`), or B.4 fails because the code runs past the end (`decode_sound` +
`prefix_mem_eq`); the fallback finds every code of at most 255 bits, so when it finds none B.4
fails too.

User code tables (B.2): `parseUserLines_spec` is the spec-level statement of what the parser
of `JBIG2/Huffman.lean` returns: the table is `userTable hd normals pl pu po`, its normal lines
form a chain from HTLOW to HTHIGH (`NormalChain`), every field fits its width, the consumed
bits are exactly the fields (`normalBits`, `codeBits`), and the line count is within
`Limits.maxHuffmanLines`.
-/

namespace JBIG2.Spec.HuffmanEquiv

open JBIG2 JBIG2.Spec.Huffman JBIG2.Huffman

/-! ## Bits and numbers -/

/-- `codeBits p` only sees the value modulo `2^p`. -/
theorem codeBits_add_mul (p : Nat) : ∀ a c, codeBits p (a * 2 ^ p + c) = codeBits p c := by
  induction p with
  | zero => intro a c; rfl
  | succ p ih =>
    intro a c
    have hp : 0 < 2 ^ p := Nat.two_pow_pos p
    have e : a * 2 ^ (p + 1) + c = 2 ^ p * (2 * a) + c := by
      rw [Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_assoc]
    simp only [codeBits]
    rw [e, Nat.mul_add_div hp]
    have e2 : 2 ^ p * (2 * a) + c = (2 * a) * 2 ^ p + c := by rw [Nat.mul_comm]
    rw [e2, ih]
    have : (2 * a + c / 2 ^ p) % 2 = c / 2 ^ p % 2 := by omega
    rw [this]

/-- `codeBits` inverts `bitsToNat` on a list of its length. -/
theorem codeBits_bitsToNat (l : List Bool) : codeBits l.length (bitsToNat 0 l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h2 : bitsToNat 0 (b :: l) = bitsToNat (2 * 0 + (if b then 1 else 0)) l := rfl
    rw [h2, bitsToNat_acc]
    have hlt := bitsToNat_lt l
    have hp : 0 < 2 ^ l.length := Nat.two_pow_pos _
    simp only [List.length_cons, codeBits]
    rw [codeBits_add_mul, ih]
    have hd : ((2 * 0 + if b = true then 1 else 0) * 2 ^ l.length + bitsToNat 0 l) / 2 ^ l.length
        = (2 * 0 + if b = true then 1 else 0) := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hd]
    cases b <;> rfl

/-- Two bit lists of the same length denoting the same number are equal. -/
theorem bitsToNat_inj {l1 l2 : List Bool} (hl : l1.length = l2.length)
    (hv : bitsToNat 0 l1 = bitsToNat 0 l2) : l1 = l2 := by
  rw [← codeBits_bitsToNat l1, ← codeBits_bitsToNat l2, hl, hv]

/-- The first `n` bits of `x`, as a number, are `x / 2^(|x| − n)`. -/
theorem bitsToNat_take_div (x : List Bool) (n : Nat) (_hn : n ≤ x.length) :
    bitsToNat 0 x / 2 ^ (x.length - n) = bitsToNat 0 (x.take n) := by
  have hx : bitsToNat 0 x = bitsToNat 0 (x.take n ++ x.drop n) := by rw [List.take_append_drop]
  rw [hx, bitsToNat_append, bitsToNat_acc]
  have hl : (x.drop n).length = x.length - n := by simp
  rw [hl]
  have hlt := bitsToNat_lt (x.drop n)
  rw [hl] at hlt
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- The zero-padded window of width `w`, cut to `n ≤ w`, is the window of width `n`. -/
theorem take_window (rem : List Bool) {n w : Nat} (hn : n ≤ w) :
    ((rem ++ List.replicate w false).take w).take n = (rem ++ List.replicate n false).take n := by
  rw [List.take_take, Nat.min_eq_left hn, List.take_append, List.take_append,
    List.take_replicate, List.take_replicate]
  congr 2
  omega

/-- The zero-padded window has its full width. -/
theorem length_window (rem : List Bool) (n : Nat) :
    ((rem ++ List.replicate n false).take n).length = n := by
  simp

/-! ## B.4 on a prefix code -/

/-- In a prefix code, a code that is a prefix of another code is that same entry. -/
theorem prefix_mem_eq {cs : CodedTable} (h : PrefixFree cs) {x y : Line × List Bool}
    (hx : x ∈ cs) (hy : y ∈ cs) (hp : x.2 <+: y.2) : x = y := by
  induction cs with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hp (ha y hy).1
    · exact absurd hp (ha x hx).2
    · exact ih hl hx hy

/-- No line has a code that is a proper prefix of a code of the table. -/
theorem lookup_none {cs : CodedTable} (h : PrefixFree cs) {l : Line} {c p : List Bool}
    (hm : (l, c) ∈ cs) (hp : p <+: c) (hlen : p.length < c.length) : lookup cs p = none := by
  unfold lookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hep
  have hep' : e.2 = p := by simpa using hep
  have := prefix_mem_eq h he hm (by rw [hep']; exact hp)
  rw [this] at hep'
  rw [← hep'] at hlen
  exact Nat.lt_irrefl _ hlen

/-- The code of a line of a prefix code looks up that line. -/
theorem lookup_some {cs : CodedTable} (h : PrefixFree cs) {l : Line} {c : List Bool}
    (hm : (l, c) ∈ cs) : lookup cs c = some l := by
  unfold lookup
  cases hf : cs.find? (fun e => e.2 == c) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ hm)
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hc : e.2 = c := by simpa using List.find?_some hf
    have := prefix_mem_eq h he hm (by rw [hc]; exact List.prefix_refl _)
    subst this
    rfl

/-- **B.4 on a prefix code**: input starting with the code of a line decodes through that
line. -/
theorem decode_of_mem {cs : CodedTable} (h : PrefixFree cs) {l : Line} {c : List Bool}
    (hm : (l, c) ∈ cs) (hc : c ≠ []) (rest : List Bool) :
    decode cs (c ++ rest) = readValue l rest := by
  have key : ∀ m k, c.length = k + m + 1 →
      decodeFrom cs (c.take k) (c.drop k ++ rest) = readValue l rest := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hlt : k < c.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.cons_append, decodeFrom]
      have ht : c.take k ++ [c[k]] = c := by
        have h1 : c.take k ++ [c[k]] = c.take (k + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
        rw [h1]; exact List.take_of_length_le (by omega)
      rw [ht, lookup_some h hm]
      simp only
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
    | succ m ih =>
      intro k hk
      have hlt : k < c.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.cons_append, decodeFrom]
      have ht : c.take k ++ [c[k]] = c.take (k + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      rw [ht, lookup_none h hm (List.take_prefix _ _) (by simp; omega)]
      exact ih (k + 1) (by omega)
  have hl : c.length = 0 + (c.length - 1) + 1 := by
    have : c.length ≠ 0 := by simpa using hc
    omega
  have := key (c.length - 1) 0 hl
  simp only [List.take_zero, List.drop_zero] at this
  exact this

/-- **What B.4 found**: a successful decode read the code of a line of the table, then that
line's value. -/
theorem decodeFrom_sound (cs : CodedTable) :
    ∀ (bits acc : List Bool) (v : Option Int) (rest : List Bool),
      decodeFrom cs acc bits = some (v, rest) →
      ∃ l c r0, (l, acc ++ c) ∈ cs ∧ bits = c ++ r0 ∧ readValue l r0 = some (v, rest) := by
  intro bits
  induction bits with
  | nil => intro acc v rest h; simp [decodeFrom] at h
  | cons b bs ih =>
    intro acc v rest h
    simp only [decodeFrom] at h
    split at h
    · rename_i l hl
      unfold lookup at hl
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hl
      have hm := List.mem_of_find?_eq_some he
      have hc : e.2 = acc ++ [b] := by simpa using List.find?_some he
      refine ⟨e.1, [b], bs, ?_, rfl, h⟩
      rw [← hc]; exact hm
    · obtain ⟨l, c, r0, hm, hb, hv⟩ := ih (acc ++ [b]) v rest h
      refine ⟨l, b :: c, r0, by simpa using hm, by rw [hb]; rfl, hv⟩

/-- `decodeFrom_sound` from an empty code word. -/
theorem decode_sound {cs : CodedTable} {bits rest : List Bool} {v : Option Int}
    (h : decode cs bits = some (v, rest)) :
    ∃ l c r0, (l, c) ∈ cs ∧ bits = c ++ r0 ∧ readValue l r0 = some (v, rest) := by
  obtain ⟨l, c, r0, hm, hb, hv⟩ := decodeFrom_sound cs bits [] v rest h
  exact ⟨l, c, r0, by simpa using hm, hb, hv⟩

/-! ## Well-coded tables -/

/-- A coded table the fast decoder handles exactly: a prefix code whose codes have 1 to 255
bits. -/
def WellCoded (cs : CodedTable) : Prop :=
  PrefixFree cs ∧ ∀ e ∈ cs, 1 ≤ e.2.length ∧ e.2.length ≤ maxPrefLen

/-- Every line output by `finish` has a code of its prefix length, at most 255. -/
theorem finish_len :
    ∀ (z : List (Line × Option Nat)) (out : CodedTable) (y : Line × List Bool),
      finish z = some out → y ∈ out → y.2.length = y.1.prefLen ∧ y.1.prefLen ≤ maxPrefLen := by
  intro z
  induction z with
  | nil => intro out y h hy; simp [finish] at h; subst h; simp at hy
  | cons e rest ih =>
    intro out y h hy
    obtain ⟨l, o⟩ := e
    cases o with
    | none => exact ih out y h hy
    | some c =>
      simp only [finish] at h
      split at h
      · rename_i hfit
        cases hr : finish rest with
        | none => rw [hr] at h; cases h
        | some out' =>
          rw [hr] at h; cases h
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨length_codeBits _ _, hfit.1⟩
          · exact ih out' y hr hy
      · cases h

/-- **B.3's output is well coded**: a prefix code with codes of 1 to 255 bits. -/
theorem assignCodes_wellCoded {t : Table} {cs : CodedTable} (h : assignCodes t = some cs) :
    WellCoded cs := by
  refine ⟨assignCodes_prefixFree h, ?_⟩
  intro e he
  have h' := h
  unfold assignCodes at h'
  obtain ⟨hl, h32⟩ := finish_len _ cs e h' he
  rw [assignPrefixCodes_eq] at h'
  obtain ⟨e', he', d, hd, -, rfl⟩ := mem_finish _ cs e h' he
  obtain ⟨h1, -⟩ := mem_canonLe _ _ t _ e' d he' hd
  simp only at hl h32 ⊢
  omega

/-! ## Bit reader facts -/

/-- A successful generic read of `k` bits had `k` bits available. -/
theorem readBitsAux_le (k : Nat) : ∀ (b : BitReader) (acc v : Nat) (b' : BitReader),
    BitSource.readBitsAux b acc k = .ok (v, b') → k ≤ b.bitsLeft := by
  induction k with
  | zero => intro _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro b acc v b' h
    simp only [BitSource.readBitsAux, BitSource.readBit] at h
    cases hrb : b.remBits with
    | nil =>
      have := BitReader.readBit_nil hrb
      rw [this] at h; cases h
    | cons x rest =>
      obtain ⟨b1, h1, hr1, -⟩ := BitReader.readBit_cons hrb
      rw [h1] at h
      have := ih b1 _ v b' h
      have e1 := BitReader.length_remBits b
      have e2 := BitReader.length_remBits b1
      rw [hrb] at e1; rw [hr1] at e2
      simp at e1; omega

/-- A successful `readBits k`: `k` bits were available; the value is the first `k` remaining
bits and the reader advanced past them. -/
theorem readBits_spec {b b' : BitReader} {k v : Nat} (h : b.readBits k = .ok (v, b')) :
    k ≤ b.bitsLeft ∧ b.remBits = codeBits k v ++ b'.remBits ∧ v < 2 ^ k ∧
      b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage := by
  have hk := readBitsAux_le k b 0 v b' h
  obtain ⟨b2, h2, hr, -, hd, hs, hg⟩ := BitReader.readBits_ok hk
  rw [h2] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : (b.remBits.take k).length = k := by
    simp [BitReader.length_remBits]; omega
  refine ⟨hk, ?_, ?_, hd, hs, hg⟩
  · rw [hr]
    conv => lhs; rw [← List.take_append_drop k b.remBits]
    congr 1
    conv => lhs; rw [← codeBits_bitsToNat (b.remBits.take k), hl]
  · have := bitsToNat_lt (b.remBits.take k); rwa [hl] at this

/-! ## The fast decoder against B.4 -/

/-- The fast result `fast` (from reader `b`) agrees with the spec result `spec`: the same
value and remaining bits (same buffer, end and stage), or an error where the spec fails. -/
def Rel (spec : Option (Option Int × List Bool)) (fast : Except Error (Option Int × BitReader))
    (b : BitReader) : Prop :=
  match spec with
  | some (v, rest) => ∃ b', fast = .ok (v, b') ∧ b'.remBits = rest ∧ b'.data = b.data ∧
      b'.stop = b.stop ∧ b'.stage = b.stage
  | none => ∃ e, fast = .error e

/-- The range bits: `readValueR` on a reader = `readValue` on its remaining bits. -/
theorem readValueR_rel (l : Line) (b : BitReader) :
    Rel (readValue l b.remBits) (readValueR l b) b := by
  unfold readValue readValueR
  by_cases hk : l.kind = .oob
  · simp only [hk, ↓reduceIte, Rel]
    exact ⟨b, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hk, ↓reduceIte]
    by_cases hr : l.rangeLen ≤ b.remBits.length
    · rw [BitReader.length_remBits] at hr
      obtain ⟨b', h, hr', -, hd, hs, hg⟩ := BitReader.readBits_ok hr
      rw [BitReader.length_remBits]
      simp only [hr, ↓reduceIte, Rel, h]
      exact ⟨b', rfl, hr', hd, hs, hg⟩
    · simp only [hr, ↓reduceIte, Rel]
      cases h : b.readBits l.rangeLen with
      | error e => exact ⟨e, rfl⟩
      | ok p =>
        obtain ⟨v, b'⟩ := p
        have := (readBits_spec h).1
        rw [← BitReader.length_remBits] at this
        exact absurd this hr

/-- `Rel` along a reader that kept buffer, end and stage. -/
theorem rel_trans {spec : Option (Option Int × List Bool)} {fast : Except Error (Option Int × BitReader)}
    {b b1 : BitReader} (h : Rel spec fast b1) (hd : b1.data = b.data) (hs : b1.stop = b.stop)
    (hg : b1.stage = b.stage) : Rel spec fast b := by
  unfold Rel at *
  split
  · rename_i v rest
    split at h
    · rename_i v' rest' he
      cases he
      obtain ⟨b', h1, h2, h3, h4, h5⟩ := h
      exact ⟨b', h1, h2, h3.trans hd, h4.trans hs, h5.trans hg⟩
    · cases ‹_ = _›
  · split at h
    · cases ‹_ = _›
    · exact h

/-- A hit of the lookup: line `l` has as code the first `n` (zero-padded) bits of `rem`. -/
def HitOK (cs : CodedTable) (rem : List Bool) (l : Line) (n : Nat) : Prop :=
  (l, (rem ++ List.replicate n false).take n) ∈ cs

/-- After a sound hit, skipping the code and reading the value agrees with B.4. -/
theorem finishHit_rel {cs : CodedTable} (hw : WellCoded cs) {b : BitReader} {l : Line}
    {n : Nat} (hh : HitOK cs b.remBits l n) :
    Rel (decode cs b.remBits) (finishHit l n b) b := by
  unfold HitOK at hh
  generalize hc : (b.remBits ++ List.replicate n false).take n = c at hh
  have hcl : c.length = n := by rw [← hc]; exact length_window _ _
  by_cases hn : n ≤ b.remBits.length
  · have hn' : n ≤ b.bitsLeft := by rwa [BitReader.length_remBits] at hn
    obtain ⟨b1, hb1⟩ := (BitReader.skipBits_ok_iff b n).mpr hn'
    obtain ⟨-, hd, hs, hg, hr⟩ := BitReader.skipBits_spec hb1
    have hct : c = b.remBits.take n := by rw [← hc, List.take_append_of_le_length hn]
    have hsplit : b.remBits = c ++ b.remBits.drop n := by rw [hct, List.take_append_drop]
    have hne : c ≠ [] := by
      intro h0; have := (hw.2 _ hh).1; simp [h0] at this
    unfold finishHit
    rw [hb1]
    simp only
    rw [hsplit, decode_of_mem hw.1 hh hne, ← hr]
    exact rel_trans (readValueR_rel l b1) hd hs hg
  · unfold finishHit
    cases hsk : b.skipBits n with
    | ok b1 =>
      have := (BitReader.skipBits_ok_iff b n).mp ⟨b1, hsk⟩
      rw [← BitReader.length_remBits] at this
      exact absurd this hn
    | error e =>
      simp only
      unfold Rel
      split
      · rename_i v rest hs
        exfalso
        obtain ⟨l', c', r0, hm', hb, -⟩ := decode_sound hs
        have p1 : c' <+: b.remBits ++ List.replicate n false := by
          rw [hb, List.append_assoc]; exact List.prefix_append _ _
        have p2 : c <+: b.remBits ++ List.replicate n false := by
          rw [← hc]; exact List.take_prefix _ _
        have hlen : c'.length ≤ b.remBits.length := by rw [hb]; simp
        rcases List.prefix_or_prefix_of_prefix p1 p2 with q | q
        · have := prefix_mem_eq hw.1 hm' hh q
          simp only [Prod.mk.injEq] at this
          rw [this.2] at hlen; omega
        · have := prefix_mem_eq hw.1 hh hm' q
          simp only [Prod.mk.injEq] at this
          rw [← this.2] at hlen; omega
      · exact ⟨e, rfl⟩

/-- A table hit at index `peekBitsPad W` is a sound hit. -/
theorem entry_hit {ft : FastTable} {b : BitReader} {l : Line} {n : Nat}
    (hi : b.peekBitsPad ft.width < ft.entries.size)
    (he : ft.entries[b.peekBitsPad ft.width] = some (l, n)) : HitOK ft.codes b.remBits l n := by
  obtain ⟨hnw, c, hm, hcl, hcv⟩ := ft.entries_ok _ hi l n he
  rw [BitReader.peekBitsPad_eq] at hcv
  have hx := length_window b.remBits ft.width
  generalize hX : (b.remBits ++ List.replicate ft.width false).take ft.width = X at hcv hx
  rw [show ft.width - n = X.length - n by rw [hx], bitsToNat_take_div _ _ (by rw [hx]; exact hnw)] at hcv
  have hc := bitsToNat_inj (by simp [hcl]; omega) hcv
  unfold HitOK
  rw [← take_window _ hnw, hX, ← hc]
  exact hm

/-- A fallback hit is a sound hit. -/
theorem slow_hit {ft : FastTable} {b : BitReader} {x : Line × Nat × Nat × Nat}
    (hx : slowFind ft.nums (b.peekBitsPad ft.window) = some x) : HitOK ft.codes b.remBits x.1 x.2.1 := by
  have hm := List.mem_of_find?_eq_some hx
  have hp := List.find?_some hx
  rw [ft.nums_eq, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  simp only [numOfAt, scale_eq, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨hfit, hv⟩ := hp
  replace hfit := ft.fits_window he (of_decide_eq_true hfit)
  rw [BitReader.peekBitsPad_eq] at hv
  have hw := length_window b.remBits ft.window
  generalize hX : (b.remBits ++ List.replicate ft.window false).take ft.window = X at hv hw
  rw [show ft.window - e.2.length = X.length - e.2.length by rw [hw],
    bitsToNat_take_div _ _ (by rw [hw]; exact hfit)] at hv
  have hc := bitsToNat_inj (by simp; omega) hv
  unfold HitOK
  simp only [numOfAt]
  rw [← take_window _ hfit, hX, hc]
  exact he

/-- **Fast = spec for any well-coded lookup table**: the table-driven decoder agrees with B.4
on the reader's remaining bits (value, remaining bits, or failure). -/
theorem FastTable.decode_rel (ft : FastTable) (hw : WellCoded ft.codes) (b : BitReader) :
    Rel (decode ft.codes b.remBits) (ft.decode b) b := by
  unfold FastTable.decode
  simp only [JBIG2.Huffman.peek_eq]
  split
  · rename_i l n he
    exact finishHit_rel hw (entry_hit _ he)
  · split
    · rename_i x hx
      exact finishHit_rel hw (slow_hit hx)
    · rename_i hnone
      unfold Rel
      split
      · rename_i v rest hs
        exfalso
        obtain ⟨l', c', r0, hm', hb, -⟩ := decode_sound hs
        have hl := (hw.2 _ hm').2
        have hfit := ft.fits_window hm' hl
        simp only at hfit
        unfold slowFind at hnone
        rw [List.find?_eq_none] at hnone
        apply hnone (numOfAt ft.window (l', c')) (by rw [ft.nums_eq]; exact List.mem_map_of_mem hm')
        simp only [numOfAt, scale_eq, Bool.and_eq_true, beq_iff_eq]
        refine ⟨decide_eq_true hl, ?_⟩
        rw [BitReader.peekBitsPad_eq]
        have hlen := length_window b.remBits ft.window
        have tw := take_window b.remBits hfit
        generalize hX : (b.remBits ++ List.replicate ft.window false).take ft.window = X at hlen tw
        rw [show ft.window - c'.length = X.length - c'.length by rw [hlen],
          bitsToNat_take_div _ _ (by rw [hlen]; exact hfit), tw]
        congr 1
        rw [hb, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _),
          List.take_of_length_le (Nat.le_refl _)]
      · exact ⟨_, rfl⟩

/-- **C4, fast = spec** (detailed form): for every table `t` accepted by B.3 and every bit
reader `b`, the table-driven decoder built from `t`'s codes returns what B.4 returns on
`b.remBits` — the same value (or OOB) and a reader with exactly the spec's remaining bits,
over the same buffer, end and stage — and fails exactly when B.4 returns `none`. -/
theorem c4_huffman_fast_rel {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    (b : BitReader) : Rel (decode cs b.remBits) ((FastTable.ofCoded cs).decode b) b :=
  FastTable.decode_rel (FastTable.ofCoded cs) (assignCodes_wellCoded h) b

/-- **C4, fast = spec** (Plan.md §4, first half of C4's "the table-driven decoder equals the
bit-by-bit decoder"): for every table `t` accepted by the code assignment of B.3
(`assignCodes t = some cs`) and every bit reader `b`, the fast decoder's value and remaining
bits equal `Spec.Huffman.decode cs b.remBits`; it errs exactly where the spec returns
`none`. -/
theorem c4_huffman_fast_eq {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    (b : BitReader) :
    ((FastTable.ofCoded cs).decode b).toOption.map (fun p => (p.1, p.2.remBits)) =
      decode cs b.remBits := by
  have := c4_huffman_fast_rel h b
  unfold Rel at this
  split at this
  · rename_i v rest hs
    obtain ⟨b', h1, h2, -⟩ := this
    rw [h1, hs]; simp [Except.toOption, h2]
  · rename_i hs
    obtain ⟨e, h1⟩ := this
    rw [h1, hs]; rfl

/-- C4 for `FastTable.ofTable`: the lookup table of any table accepted by B.3 decodes as B.4
with that table's codes. -/
theorem c4_ofTable {t : Table} {ft : FastTable} (h : FastTable.ofTable t = some ft) (b : BitReader) :
    ∃ cs, assignCodes t = some cs ∧ ft.codes = cs ∧ Rel (decode cs b.remBits) (ft.decode b) b := by
  unfold FastTable.ofTable at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨cs, hcs, rfl, c4_huffman_fast_rel hcs b⟩

/-! ## User tables (B.2): what the parser returns -/

/-- The normal lines of a code table segment (B.2 step 5): a chain starting at `cur`, each
line's `RANGELOW` the running value, `PREFLEN < 2^ps`, `RANGELEN < 2^rs`, continuing while
the running value is below `high` and stopping once it is not. -/
def NormalChain (ps rs : Nat) (high : Int) : Int → List Line → Prop
  | cur, [] => high ≤ cur
  | cur, l :: rest => cur < high ∧ l.rangeLow = cur ∧ l.kind = .normal ∧ l.prefLen < 2 ^ ps ∧
      l.rangeLen < 2 ^ rs ∧ NormalChain ps rs high (cur + 2 ^ l.rangeLen) rest

/-- The bits of the normal lines: `PREFLEN` in `ps` bits, then `RANGELEN` in `rs` bits. -/
def normalBits (ps rs : Nat) : List Line → List Bool
  | [] => []
  | l :: rest => codeBits ps l.prefLen ++ codeBits rs l.rangeLen ++ normalBits ps rs rest

/-- The normal-line loop reads a chain and exactly its bits, within its budget. -/
theorem readNormalLines_spec (M ps rs : Nat) (high : Int) :
    ∀ (budget : Nat) (b : BitReader) (cur : Int) (ls : List Line) (b' : BitReader),
      readNormalLines M ps rs high budget b cur = .ok (ls, b') →
      NormalChain ps rs high cur ls ∧ b.remBits = normalBits ps rs ls ++ b'.remBits ∧
        ls.length ≤ budget := by
  intro budget
  induction budget with
  | zero =>
    intro b cur ls b' h
    unfold readNormalLines at h
    split at h
    · cases h; exact ⟨by simp only [NormalChain]; omega, rfl, Nat.le_refl _⟩
    · cases h
  | succ k ih =>
    intro b cur ls b' h
    unfold readNormalLines at h
    split at h
    · cases h; exact ⟨by simp only [NormalChain]; omega, rfl, Nat.zero_le _⟩
    · rename_i hlt
      simp only at h
      split at h; · cases h
      rename_i p b1 h1
      split at h; · cases h
      rename_i r b2 h2
      split at h; · cases h
      rename_i rest b3 h3
      cases h
      obtain ⟨-, e1, p1, -⟩ := readBits_spec h1
      obtain ⟨-, e2, r2, -⟩ := readBits_spec h2
      obtain ⟨c3, e3, l3⟩ := ih b2 _ rest b' h3
      refine ⟨⟨by omega, rfl, rfl, p1, r2, c3⟩, ?_, by simp; omega⟩
      rw [e1, e2, e3]
      simp [normalBits]

/-- **What the B.2 parser returns** (spec-level statement for `parseUserLines`): on success,
the table is `userTable hd normals pl pu po` where the normal lines form the B.2 chain from
HTLOW to HTHIGH, each field fits its width (HTPS bits for prefix lengths, HTRS bits for range
lengths), `po = 0` without HTOOB, the bits consumed are exactly those fields in order, and the
table has at most `L.maxHuffmanLines` lines. -/
theorem parseUserLines_spec {L : Limits} {hd : CodeTableHeader} {b b' : BitReader} {t : Table}
    (h : parseUserLines L hd b = .ok (t, b')) :
    ∃ normals pl pu po,
      t = userTable hd normals pl pu po ∧
      NormalChain hd.prefixSize hd.rangeSize hd.high hd.low normals ∧
      pl < 2 ^ hd.prefixSize ∧ pu < 2 ^ hd.prefixSize ∧ po < 2 ^ hd.prefixSize ∧
      (hd.oob = false → po = 0) ∧
      b.remBits = normalBits hd.prefixSize hd.rangeSize normals ++ codeBits hd.prefixSize pl ++
        codeBits hd.prefixSize pu ++ (if hd.oob then codeBits hd.prefixSize po else []) ++
        b'.remBits ∧
      t.length ≤ L.maxHuffmanLines := by
  unfold parseUserLines at h
  simp only at h
  split at h
  · rename_i hfix
    split at h; · cases h
    rename_i normals b1 h1
    split at h; · cases h
    rename_i pl b2 h2
    split at h; · cases h
    rename_i pu b3 h3
    obtain ⟨c1, e1, l1⟩ := readNormalLines_spec _ _ _ _ _ _ _ _ _ h1
    obtain ⟨-, e2, q2, -⟩ := readBits_spec h2
    obtain ⟨-, e3, q3, -⟩ := readBits_spec h3
    cases ho : hd.oob
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      refine ⟨normals, pl, pu, 0, rfl, c1, q2, q3, Nat.two_pow_pos _, fun _ => rfl, ?_, ?_⟩
      · rw [e1, e2, e3]; simp
      · simp [userTable, ho] at hfix l1 ⊢; omega
    · simp only [ho, ↓reduceIte] at h
      split at h; · cases h
      rename_i po b4 h4
      obtain ⟨-, e4, q4, -⟩ := readBits_spec h4
      cases h
      refine ⟨normals, pl, pu, po, rfl, c1, q2, q3, q4, fun h => (by cases h), ?_, ?_⟩
      · rw [e1, e2, e3, e4]; simp
      · simp [userTable, ho] at hfix l1 ⊢; omega
  · cases h

/-- When the fixed lines alone exceed the limit, the parser fails with `limitExceeded`. -/
theorem parseUserLines_limit {L : Limits} {hd : CodeTableHeader} (b : BitReader)
    (h : L.maxHuffmanLines < 2 + hd.oob.toNat) :
    parseUserLines L hd b = .error (Error.limitExceeded .huffmanLines .huffman (b.bpos / 8)
      (2 + hd.oob.toNat) L.maxHuffmanLines) := by
  unfold parseUserLines
  simp only
  simp only [show ¬ (2 + hd.oob.toNat ≤ L.maxHuffmanLines) by omega, ↓reduceIte]

end JBIG2.Spec.HuffmanEquiv
