Deciding whether the first player wins impartial Node Kayles is PSPACE-complete
on connected planar graphs of maximum degree at most 311 that are 3-degenerate.
This entry formalizes the reduction from directed vertex Geography described
in version 1.5 of the preprint. Both winning predicates follow the rules of
play directly.

All 23 statements have proofs. The proof of Geography hardness transfers
the result of lax-512824 by showing that the two definitions give the same
encoding, the same graph class, and the same winner.

The proofs cover polynomial-space membership for both games, the
one-exit source transformation, the polynomial-time graph construction,
the game value identity, winner preservation, connectivity, linear size,
maximum degree, degeneracy, and straight-line planarity. Every output of
the hardness reduction satisfies all four graph restrictions, on both
yes-instances and no-instances.
