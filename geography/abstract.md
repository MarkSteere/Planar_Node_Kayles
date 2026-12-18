Deciding whether the first player wins directed vertex Geography is PSPACE-hard
on planar bipartite digraphs of maximum total degree at most three. The first
turn marks the designated start. Degree counts entering and leaving arcs
together. The graph need not be connected. Every input word, including every
no-instance, maps to a graph in this class.

This proves the hardness part of the corollary of Lichtenstein and Sipser
(1980) under that degree convention. We give a separate reduction from a
signed formula game in which the universal player chooses first. The proof
constructs a straight-line drawing with one bend per return route, splits
each crossing center to keep the degree bound, and analyzes play directly
on the finished graph.

A single program prints the vertex count, start mark, and directed adjacency
matrix. Its correctness proof covers malformed inputs. The polynomial time
bound follows from the compiler theorem for bounded programs.
