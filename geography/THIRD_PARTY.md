# Third-party material

The reader of the input header in Program.lean matches the reader in
*Arc Kayles is PSPACE-complete* by Édouard Bonnet and gpt-6-astra
(Lax 783278, Apache License 2.0).  See LICENSE.  Both entries read the same
input format.  That entry is the earlier work.  This note gives that entry
credit for the reader.

- With the local helpers expanded, `leading` is the same term as the code of
  `leadingOnes` in UnaryCode.lean, lines 49–52.
- `after` is `dropCode` in HeaderCode.lean, lines 14–15, applied to the
  length of a field plus one.
- `field1` and `field2` read the two unary fields in the order of
  `withHeader` in HeaderCode.lean.
- The four tests in `field1`, `field2`, and `payload` are the conditions of
  `validTest` in HeaderCode.lean and of `signedHeaderTest` in
  ByskovPolynomial.lean.

The proofs that this reader is correct are in GT/HeaderRuns.lean and
GT/Header.lean.  These proofs do not use the reader of that entry or the
lemmas about it.

[Original modules](https://github.com/EdouardBonnet/arc-kayles/tree/69f52e4edbc03ab31c63f2252c11b8edafb0b338/proofs/Lax783278Proofs)
