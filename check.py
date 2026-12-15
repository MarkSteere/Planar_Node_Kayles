"""Finite checks for "A reduction from directed Geography to planar Node Kayles".

Run python3 check.py with Python 3.10 or later. Only the standard library
is required. Allow a few minutes for the exhaustive checks. All labeled
instances are processed separately, with no isomorphism shortcuts.
The paper's tables are checked row by row. Further tests cover its source
preparation, charge formula, game-tree correspondence and structural claims.
The computed game values do not depend on the identity being tested.
These finite tests supplement the proof.
"""

from functools import cache, reduce
from itertools import combinations, product
from operator import or_, xor


def mex(values):
    n = 0
    while n in values:
        n += 1
    return n


def bits(mask):
    """Indices of the set bits in increasing order."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def path_table(limit):
    """For paths of 0 to limit vertices, compute values and each move's result."""
    values = [0]
    options = [()]
    for n in range(1, limit + 1):
        row = tuple(values[max(i - 2, 0)] ^ values[max(n - i - 1, 0)]
                    for i in range(1, n + 1))
        values.append(mex(set(row)))
        options.append(row)
    return values, options


SIZE = {4: 13, 8: 68}
VALUE, OPTIONS = path_table(max(SIZE.values()))


def check_paths():
    digits = ("0112031103" "3224052233" "0113021104" "5274011203"
              "1103322445" "5233011302" "110453748")
    assert VALUE == list(map(int, digits))
    for start in range(0, len(VALUE), 10):
        print(f"p[{start:2d}..{min(start+9, 68):2d}]", *VALUE[start:start+10])
    for n, witnesses in [(13, (7, 4, 1, 2)), (68, (17, 6, 5, 2, 3, 4, 19, 1))]:
        results = tuple(OPTIONS[n][i - 1] for i in witnesses)
        assert results == tuple(range(len(witnesses)))
        assert set(results) == set(OPTIONS[n])
        assert SIZE[VALUE[n]] == n
        print(f"P{n}  moves {witnesses} leave {results}")


def sources(n, prepared=True):
    """Connected bipartite digraphs on range(n) with the stated degree bounds.

    Connectivity and bipartiteness ignore directions. Opposite arcs count
    separately toward the total degree. At most five vertices are used, so
    all bipartite underlying graphs are planar. Before preparation we allow
    arcs into 0 and bound only total degree.
    """
    heads = range(1 if prepared else 0, n)
    possible = [(u, v) for u in range(n) for v in heads if u != v]
    for m in range(n - 1, 3 * n // 2 + 1):
        for arcs in combinations(possible, m):
            indeg, outdeg = [0] * n, [0] * n
            neighbors = [[] for _ in range(n)]
            for u, v in arcs:
                outdeg[u] += 1
                indeg[v] += 1
                neighbors[u].append(v)
                neighbors[v].append(u)
            if any(i + j > 3 or (prepared and max(i, j) > 2)
                   for i, j in zip(indeg, outdeg)):
                continue
            if prepared and outdeg[0] == 0:
                continue
            color = {0: 0}
            stack = [0]
            while stack:
                u = stack.pop()
                for v in neighbors[u]:
                    if v not in color:
                        color[v] = 1 - color[u]
                        stack.append(v)
            if len(color) == n and all(color[u] != color[v] for u, v in arcs):
                yield arcs, tuple(color[v] for v in range(n))


def geography(arcs):
    """Initially vertex 0 is visited, and the first turn chooses an arc."""
    @cache
    def play(u, seen):
        return mex({play(v, seen | (1 << v))
                    for a, v in arcs if a == u and not seen & (1 << v)})

    answer = play(0, 1)
    play.cache_clear()
    return answer


def reachable(arcs):
    """Vertices reachable by a directed walk from 0, including 0 itself."""
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for a, v in arcs:
            if a == u and v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def prepare(arcs):
    """Proposition 2. Original start 0 becomes 1, with a new start 0."""
    edges = {(u, v) for u, v in arcs if v != 0}
    keep = reachable(edges)
    edges = {(u, v) for u, v in edges if u in keep}
    fresh = max(keep) + 1

    # Replace each three-entry sink with three leaves, reusing the sink
    # for one of them. Each arrival still ends play.
    for v in sorted(keep):
        parents = sorted(u for u, b in edges if b == v)
        if len(parents) == 3:
            for u in parents[1:]:
                edges.remove((u, v))
                edges.add((u, fresh))
                fresh += 1

    exits = sorted(v for u, v in edges if u == 0)
    if len(exits) == 3:
        _, b, c = exits
        x, y = fresh, fresh + 1
        edges.difference_update({(0, b), (0, c)})
        edges.update({(0, x), (x, y), (y, b), (y, c)})

    # Relabel consecutively and prepend the compulsory first turn.
    ids = {v: i for i, v in enumerate(sorted(reachable(edges)), 1)}
    return ((0, 1),) + tuple(sorted((ids[u], ids[v]) for u, v in edges))


def check_preparation():
    """Compare winners including the compulsory first marking in the old game."""
    count = 0
    for n in range(1, 6):
        for arcs, _ in sources(n, prepared=False):
            new = prepare(arcs)
            # Also exercise duplicate removal, outside the simple input set.
            assert prepare(arcs + arcs) == new
            vertices = set(range(1 + max(max(pair) for pair in new)))
            assert reachable(new) == vertices and len(new) == len(set(new))
            assert [e for e in new if 0 in e] == [(0, 1)]
            color = {0: 0}
            stack = [0]
            while stack:
                u = stack.pop()
                parents = [a for a, b in new if b == u]
                children = [b for a, b in new if a == u]
                assert max(len(parents), len(children)) <= 2
                assert len(parents) + len(children) <= 3
                for v in children:
                    if v not in color:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    assert color[u] != color[v]
            assert color.keys() == vertices
            source_rotation(new, len(vertices))  # Certify planarity too.

            # After player 1 marks the old start, player 2 chooses an arc.
            # With the added leaf, player 1 instead has one forced arc.
            old_first_wins = geography(arcs) == 0
            new_first_wins = geography(new) != 0
            assert old_first_wins == new_first_wins, (arcs, new)
            count += 1
    assert count == 10012
    print(f"Geography preparation preserved the winner on {count:,} inputs.",
          flush=True)


def construct(arcs, colors, start):
    """Encode the connected construction by closed neighborhoods and paths.

    Bit i denotes action i in the supplied arc order. If present, the extra
    vertex d has index len(arcs). A path is (weight, mask of attachments).
    When d is needed, join it to the first listed action out of vertex 0.
    """
    h = [start if c == 0 else 12 ^ start for c in colors]
    closed = [1 << i for i in range(len(arcs))]
    paths = []
    reply = {}
    for v in range(len(colors)):
        incoming = [i for i, (_, b) in enumerate(arcs) if b == v]
        outgoing = [i for i, (a, _) in enumerate(arcs) if a == v]
        for group in (incoming, outgoing):
            for i, j in combinations(group, 2):
                closed[i] |= 1 << j
                closed[j] |= 1 << i
        for i in incoming:
            for j in outgoing:
                paths.append((h[v], (1 << i) | (1 << j)))
        if incoming and outgoing:
            reply[v] = len(paths)
            paths.append((12 ^ h[v], sum(1 << i for i in outgoing)))

    for i, (u, _) in enumerate(arcs):
        target = 0 if u == 0 else h[u]
        incident = (w for w, mask in paths if mask & (1 << i))
        delta = reduce(xor, incident, target)
        for w in SIZE:
            if delta & w:
                paths.append((w, 1 << i))

    balance = reduce(xor, (w for w, _ in paths), 0)
    if balance:
        d = 1 << len(arcs)
        first = next(i for i, (u, _) in enumerate(arcs) if u == 0)
        closed[first] |= d
        closed.append(d | (1 << first))
        for w in SIZE:
            if balance & w:
                paths.append((w, d))
    assert reduce(xor, (w for w, _ in paths), 0) == 0
    return closed, paths, reply


def subset_table(entries, op):
    """Table indexed by subsets. Bit j includes entries[j]."""
    table = [0]
    for x in entries:
        table += [op(old, x) for old in table]
    return table


def submasks(allowed):
    """All subsets of the selected bits, including the empty subset."""
    mask = allowed
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & allowed


def verify(arcs, colors, start, closed, paths, geography_value):
    """Count reachable pairs (K,R) and test Proposition 6 whenever admissible.

    K has a mask of surviving actions and d (if any), and a mask of
    intact, individually indexed paths, including ones that are now loose.
    R is a mask of selected arcs. We forget the order of moves, which vertex
    of a path was played, and all fragments from cuts. None affects K or R.
    """
    n = len(arcs)
    h = [start if c == 0 else 12 ^ start for c in colors]
    actions = (1 << n) - 1
    all_live = (1 << len(closed)) - 1
    all_paths = (1 << len(paths)) - 1
    weights = [w for w, _ in paths]
    sizes = [SIZE[w] for w in weights]
    attachments = [mask for _, mask in paths]
    incident = [sum(1 << j for j, m in enumerate(attachments) if m & (1 << i))
                for i in range(len(closed))]

    # The same incidence data serve both games. The ordinary solver takes
    # values of loose components and path fragments from the path recurrence.
    touching = subset_table(incident, or_)
    erased_by_cuts = subset_table(attachments, or_)
    total = subset_table(weights, xor)
    loose_value = subset_table([VALUE[k] for k in sizes], xor)
    cuts = [set(OPTIONS[k]) for k in sizes]

    def sg(live, intact):
        linked = intact & touching[live]
        return ordinary(live, linked) ^ loose_value[intact ^ linked]

    @cache
    def ordinary(live, linked):
        """Unrestricted Node Kayles, using no charge or support tests."""
        options = set()
        for i in bits(live):
            options.add(sg(live & ~closed[i], linked & ~incident[i]))
        for j in bits(linked):
            rest = sg(live & ~attachments[j], linked ^ (1 << j))
            # Each cut leaves detached fragments and exactly the same rest.
            options.update(rest ^ q for q in cuts[j])
        return mex(options)

    @cache
    def restricted(live, linked):
        """Only surviving actions whose incident path weights XOR to zero."""
        options = set()
        for i in bits(live & actions):
            if total[linked & incident[i]] == 0:
                after = live & ~closed[i]
                still_linked = linked & ~incident[i] & touching[after]
                options.add(restricted(after, still_linked))
        return mex(options)

    @cache
    def admissible(live, record):
        entered = {0} | {arcs[i][1] for i in bits(record)}
        tails = {arcs[i][0] for i in bits(live & actions)}
        return len(entered & tails) <= 1

    def compare_routes(token, visited, live, intact):
        # Lemma 5. Compare actual choices at every node of the two trees.
        legal = {i for i, (u, v) in enumerate(arcs)
                 if u == token and v not in visited}
        zero = {i for i in bits(live & actions)
                if total[intact & incident[i]] == 0}
        assert legal == zero, (arcs, token, visited, legal, zero)
        for i in legal:
            v = arcs[i][1]
            compare_routes(v, visited | {v}, live & ~closed[i],
                           intact & ~incident[i])

    compare_routes(0, {0}, all_live, all_paths)
    initial = sg(all_live, all_paths)
    assert initial == geography_value, (arcs, paths, initial, geography_value)
    reached = checked = 0

    # Selected vertices in Node Kayles are pairwise nonadjacent. They can
    # therefore be replayed in any order. Play the selected actions first,
    # then d if selected, then cut any subset of the paths still intact.
    # A cut affects no other path. Further moves in fragments do not change
    # the pair. This enumerates every reachable pair without requiring that
    # intermediate states be admissible. Conversely every choice is legal.
    for record in range(1 << n):
        if any((closed[i] & record) != (1 << i) for i in bits(record)):
            continue
        live = all_live
        for i in bits(record):
            live &= ~closed[i]
        intact = all_paths & ~touching[record]

        # Lemma 4. After these actions, a cut cannot change the charge of
        # an action that survives it. Playing d only removes balancing paths.
        entered = {0} | {arcs[i][1] for i in bits(record)}
        departed = {arcs[i][0] for i in bits(record)}
        for i in bits(live & actions):
            u, v = arcs[i]
            charge = (0 if u in entered else h[u]) ^ (h[v] if v in departed else 0)
            assert total[intact & incident[i]] == charge, (arcs, record, i)

        choices = [(live, intact)]
        if live & (1 << n):  # d survives the recorded moves
            choices.append((live & ~closed[n], intact & ~incident[n]))

        # Choosing d and cutting its balancing paths can yield the same K.
        # Keep a separate set for each R so that pair is counted only once.
        seen = set()
        for active, available in choices:
            for cut in submasks(available):
                a = active & ~erased_by_cuts[cut]
                p = available ^ cut
                if (a, p) in seen:
                    continue
                seen.add((a, p))
                if admissible(a, record):
                    checked += 1
                    actual = sg(a, p)
                    g = restricted(a, p & touching[a])
                    assert g <= 2 and actual == total[p] ^ g, (
                        arcs, paths, a, p, record, actual, total[p], g)
        reached += len(seen)

    ordinary.cache_clear()
    restricted.cache_clear()
    admissible.cache_clear()
    return reached, checked


def compare():
    # Reproduce each row of the first table in the reproducibility section.
    expected = {2: [2, 0, 4, 4],
                3: [6, 8, 1754, 1746],
                4: [84, 114, 579642, 577098],
                5: [828, 2736, 98211768, 97761792]}
    print("n      sources    without d    with d    starts   reachable   admissible")
    totals = [0, 0, 0, 0]
    at_bound = 0
    for n in range(2, 6):
        counts = [0, 0, 0, 0]
        for arcs, colors in sources(n):
            target = geography(arcs)
            ports = source_rotation(arcs, n)
            for start in (4, 8):
                closed, paths, _ = construct(arcs, colors, start)
                degree = check_structure(arcs, colors, start, closed, paths, ports)
                at_bound += degree == 311
                reached, checked = verify(arcs, colors, start, closed, paths, target)
                counts[len(closed) - len(arcs)] += 1
                counts[2] += reached
                counts[3] += checked
        a, b, r, c = counts
        assert counts == expected[n], (n, counts)
        print(f"{n} {((a+b)//2):12} {a:12} {b:9} {a+b:9} {r:11} {c:12}", flush=True)
        totals = [x + y for x, y in zip(totals, counts)]
    a, b, r, c = totals
    print(f"All {(a+b)//2:10} {a:12} {b:9} {a+b:9} {r:11} {c:12}", flush=True)
    assert totals == [920, 2858, 98793168, 98340640]
    assert at_bound == 252
    print(f"All {a+b:,} graphs are connected, planar and 3-degenerate.")
    print(f"Maximum degree is at most 311, attained by {at_bound} graphs.",
          flush=True)


def expand(closed, paths):
    """Expand every path and return the ordinary adjacency list in bit masks."""
    adj = [row & ~(1 << i) for i, row in enumerate(closed)]
    offsets = []
    for weight, mask in paths:
        first = len(adj)
        offsets.append(first)
        n = SIZE[weight]
        path = ((1 << n) - 1) << first
        for i in bits(mask):
            adj[i] |= path
        for j in range(n):
            v = first + j
            row = mask
            if j:
                row |= 1 << (v - 1)
            if j + 1 < n:
                row |= 1 << (v + 1)
            adj.append(row)
    return tuple(adj), offsets


def spherical(order):
    """Test a rotation system of a connected graph by Euler's formula.

    The neighbors of each vertex are listed in cyclic order. After arriving
    along an edge, take the next edge around that vertex. Each orbit of this
    permutation traces one face of the corresponding orientable embedding.
    Euler characteristic 2 means the surface is a sphere.
    """
    successor = {}
    for u, row in enumerate(order):
        for v, w in zip(row, row[1:] + row[:1]):
            successor[v, u] = (u, w)
    edges = len(successor) // 2
    faces = int(edges == 0)  # A single isolated vertex has one face.
    while successor:
        start, step = successor.popitem()
        faces += 1
        while step != start:
            step = successor.pop(step)
    return len(order) - edges + faces == 2


def source_rotation(arcs, n):
    """Find a plane cyclic order of arc indices at each source vertex.

    Subdivide each arc once, keeping opposite arcs distinct. At a vertex
    of degree at most three there are at most two cyclic orders to try.
    This small exhaustive search is only for the finite tests.
    """
    choices = []
    for u in range(n):
        row = [i for i, arc in enumerate(arcs) if u in arc]
        assert len(row) <= 3
        choices.append([row, row[::-1]] if len(row) == 3 else [row])
    for ports in product(*choices):
        order = [[n + i for i in row] for row in ports] + list(arcs)
        if spherical(order):
            return ports
    raise AssertionError(("No plane source rotation", arcs))


def check_structure(arcs, colors, start, closed, paths, ports):
    """Construct and verify the planar embedding in Lemma 7, then check bounds."""
    adj, offsets = expand(closed, paths)
    order = [[] for _ in adj]
    # A two-terminal path is identified by its weight and its two terminals.
    # Opposite arcs have a separate transition at each endpoint, of different
    # weights. A path with one attachment forms a fan at that attachment.
    links = {}
    for (weight, mask), first in zip(paths, offsets, strict=True):
        seq = list(range(first, first + SIZE[weight]))
        a, *other = bits(mask)
        assert len(other) <= 1
        if other:
            key = (weight, mask)
            assert key not in links
            links[key] = seq
        else:
            order[a].extend(seq)
        for k in seq:
            row = [a]
            if k > seq[0]:
                row.append(k - 1)
            row.extend(other)
            if k < seq[-1]:
                row.append(k + 1)
            order[k] = row

    # Each incident action sees the other ports around its source disk in
    # cyclic order. A strip is traversed in reverse order at the far end.
    used = set()
    for v, row in enumerate(ports):
        h = start if colors[v] == 0 else 12 ^ start
        for k, i in enumerate(row):
            for j in row[k+1:] + row[:k]:
                exits = (arcs[i][0] == v) + (arcs[j][0] == v)
                block = [] if exits == 1 else [j]  # conflict edge
                if exits == 1 or (exits == 2 and len(row) == 3):
                    weight = h if exits == 1 else 12 ^ h
                    key = (weight, (1 << i) | (1 << j))
                    block.extend(links[key])
                    used.add(key)
                order[i].extend(block if i < j else reversed(block))
    assert used == links.keys()
    d = len(arcs)
    if len(closed) > d:
        first = next(i for i, (u, _) in enumerate(arcs) if u == 0)
        order[d].append(first)
        order[first].append(d)

    # Confirm this describes exactly the expanded simple graph. The bit
    # count and sum together exclude duplicate neighbors.
    for i, row in enumerate(order):
        assert i not in row and len(row) == adj[i].bit_count()
        assert sum(1 << v for v in row) == adj[i]
    seen = {0}
    stack = [0]
    while stack:
        for v in order[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == len(adj)
    assert spherical(order), (arcs, start)

    # Check the paper's actual 3-degeneracy order. Path vertices are
    # numbered from one end to the other, and d follows the actions.
    live = (1 << len(adj)) - 1
    for i in range(len(closed), len(adj)):
        assert (adj[i] & live).bit_count() <= 3
        live ^= 1 << i
    for i in reversed(range(len(closed))):
        assert (adj[i] & live).bit_count() <= 3
        live ^= 1 << i
    assert live == 0
    assert all(len(row) <= 4 for row in order[len(closed):])
    if len(closed) > d:
        assert len(order[d]) <= 82
    maximum = max(map(len, order))
    assert maximum <= 311, (arcs, start, maximum)
    return maximum


def move(adj, live, i):
    assert live & (1 << i)
    return live & ~((1 << i) | adj[i])


def graph_values(adj, positions):
    """Use ordinary vertex deletions, component splitting and memoization only."""
    @cache
    def connected(component):
        return mex({solve(move(adj, component, i)) for i in bits(component)})

    def solve(live):
        result = 0
        while live:
            frontier = live & -live
            component = frontier
            live -= frontier
            while frontier:
                bit = frontier & -frontier
                frontier -= bit
                new = adj[bit.bit_length() - 1] & live
                frontier |= new
                component |= new
                live ^= new
            result ^= connected(component)
        return result

    results = tuple(solve(live) for live in positions)
    connected.cache_clear()
    return results

def expanded_cores(arcs, adj, paths, offsets, n_live):
    """Cross-check small examples by exploring the expanded graph directly.

    Keep each full path until a move erases or cuts it. All choices of a
    cut inside one path give the same core when fragments are set aside.
    The ordinary solver will still try every legal move on each such core.
    """
    action_mask = (1 << len(arcs)) - 1
    terminals = (1 << n_live) - 1
    masks = [((1 << SIZE[w]) - 1) << first
             for (w, _), first in zip(paths, offsets, strict=True)]

    def path_xor(vertices):
        return reduce(xor, (w for (w, _), mask in zip(paths, masks)
                            if mask & vertices), 0)

    @cache
    def zero_game(live):
        return mex({zero_game(move(adj, live, i)) for i in bits(live & action_mask)
                    if path_xor(adj[i] & live) == 0})

    pending = [((1 << len(adj)) - 1, 0)]
    seen = set()
    predictions = {}
    admissible = 0
    while pending:
        live, record = pending.pop()
        if (live, record) in seen:
            continue
        seen.add((live, record))
        entered = {0} | {arcs[i][1] for i in bits(record)}
        tails = {arcs[i][0] for i in bits(live & action_mask)}
        if len(entered & tails) <= 1:
            admissible += 1
            predictions[live] = path_xor(live) ^ zero_game(live)
        for i in bits(live & terminals):
            pending.append((move(adj, live, i), record | ((1 << i) & action_mask)))
        for first, mask in zip(offsets, masks):
            if live & mask:
                assert live & mask == mask
                pending.append((move(adj, live, first) & ~mask, record))
    zero_game.cache_clear()
    return predictions, (len(seen), admissible)


# Name, arcs in index order, start label, vertex count, presence of d, value.
BOARDS = [
    ("two arcs", ((0, 1), (1, 2)), 4, 164, False, 0),
    ("two exits at start", ((0, 1), (0, 2), (1, 3)), 4, 165, False, 2),
    ("opposite arcs", ((0, 1), (1, 2), (2, 1)), 8, 218, True, 0),
    ("three arcs", ((0, 1), (1, 2), (2, 3)), 4, 301, False, 1),
    ("two exits after start", ((0, 1), (1, 2), (1, 3)), 8, 302, True, 0),
    ("four arcs", ((0, 1), (1, 2), (2, 3), (3, 4)), 4, 328, False, 0),
    ("two entries, one exit", ((0, 1), (0, 2), (3, 2), (2, 4)), 4, 465, True, 2),
]


def samples():
    """Reproduce the second table, test replies and solve admissible cores."""
    print("Expanded graphs, with the initial value first in each row")
    count = 0
    for name, arcs, start, size, has_d, target in BOARDS:
        n = 1 + max(v for pair in arcs for v in pair)
        colors = next(c for a, c in sources(n) if a == tuple(sorted(arcs)))
        closed, paths, reply = construct(arcs, colors, start)
        adj, offsets = expand(closed, paths)
        assert len(adj) == size and len(closed) == len(arcs) + has_d
        assert geography(arcs) == target
        for i, row in enumerate(adj):
            assert not (row >> i) & 1
            assert all((adj[j] >> i) & 1 for j in bits(row))
        full = (1 << size) - 1
        positions = [full]
        expected = [target]
        if size == 302:
            positions.append(move(adj, full, len(arcs)))  # Take d.
            expected.append(8)
        if size == 328:
            # Figure 1. Take e3, then vertex 4 of the reply path at 3.
            early = move(adj, full, 2)
            restored = move(adj, early, offsets[reply[3]] + 3)
            assert (early.bit_count(), restored.bit_count()) == (178, 174)
            positions.extend([early, restored])
            expected.extend([4, 0])
        if size == 465:
            # First play vertex 17 of the balancing path of weight 8.
            # After arc (3,2), compare two replies. Cut vertex 2 of
            # the reply path at 2, or vertex 4 of the private path of
            # weight 8 on arc (2,4). Both start from the same position.
            d = 1 << len(arcs)
            cut = offsets[paths.index((8, d))] + 16
            before = move(adj, full, cut)
            early = move(adj, before, 2)
            restore = move(adj, early, offsets[reply[2]] + 1)
            win = move(adj, early, offsets[paths.index((8, 1 << 3))] + 3)
            positions.extend([before, early, restore, win])
            expected.extend([10, 12, 10, 0])
        predicted, counts = expanded_cores(arcs, adj, paths, offsets, len(closed))
        assert counts == verify(arcs, colors, start, closed, paths, target)
        count += counts[1]
        results = graph_values(adj, positions + list(predicted))
        values = results[:len(positions)]
        assert results[len(positions):] == tuple(predicted.values()), name
        flag = "with d" if len(closed) > len(arcs) else "no d"
        print(f"{name:24} {size:3} {flag:7} {values}", flush=True)
        assert values == tuple(expected), (name, values, expected)
    assert count == 4100
    print(f"Graph-only solver confirmed {count:,} admissible pairs on seven graphs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    check_paths()
    check_preparation()
    compare()
    samples()
    print("All checks passed.")
