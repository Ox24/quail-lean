"""Count possible totals and cross-source overlaps from partial proof evidence."""
from collections import Counter, defaultdict


def cell(mixed, labels):
    """Census.real_iff. Each pure block contributes one entry in labels."""
    counts = Counter(labels)
    s = sum(counts.values())
    if type(mixed) is not int or mixed < 0:
        raise ValueError("Mixed block count must be a nonnegative integer")
    if mixed + s == 0:
        return {(0, 0)}
    out = set()
    for d in range(1, mixed + s + 1):
        if not mixed and d >= len(counts):
            out.add((d, 0))
        cap = min(d, 2 * mixed + s - d, mixed + s - max(counts.values(), default=0))
        out.update((d, b) for b in range(max(1, d - s), cap + 1))
    return out


def support(evidence, capacity=None):
    """Triples (source, proved equality key, observation key), all hashable.

    Repeated equality keys must imply equal semantics. Different observations
    must imply unequal semantics. These are input obligations for each domain.
    An optional capacity maps each observation to a bound on its class count.
    A cell absent from that mapping has no possible answer.
    """
    cells, seen = defaultdict(lambda: defaultdict(set)), {}
    for source, block, obs in evidence:
        if seen.setdefault(block, obs) != obs:
            raise ValueError("Contradictory observation for a proved equal pair")
        cells[obs][block].add(source)
    spectrum = {(0, 0)}
    for observation, blocks in cells.items():
        pure = [next(iter(c)) for c in blocks.values() if len(c) == 1]
        local = cell(len(blocks) - len(pure), pure)
        if capacity is not None:
            cap = capacity.get(observation, 0)
            if type(cap) is not int or cap < 0:
                raise ValueError("An observation capacity must be a nonnegative integer")
            local = {(i, j) for i, j in local if i <= cap}
        spectrum = {(d + i, b + j) for d, b in spectrum for i, j in local}
    return spectrum


def prefixes(n, r, length, k, records):
    """Visibility of the first k returns. Empty output means inconsistent evidence."""
    from .domain import spectrum
    if type(k) is not int or not 0 <= k <= r:
        raise ValueError("Use 0..r return probes")
    capacities = Counter()
    for q, limit in enumerate(spectrum(n, r, length)["quotas_by_period_from_1"], 1):
        for a in range(1, limit + 1):
            obs = tuple(a*q if j % q == 0 else 0 for j in range(1, k+1))
            capacities[obs] += 1
    rows = []
    for src, block, obs in records:
        if len(obs) != k or any(type(x) is not int or x < 0 for x in obs):
            raise ValueError("Expected k natural return counts per observation")
        rows.append((src, block, tuple(obs)))
    return support(rows, capacities)


def deadline(row):
    r, gaps = row
    if not (type(r) is int and 0 <= r < 12 and 3 <= len(gaps) <= 6
            and all(type(g) is int and 1 <= g <= 4 for g in gaps) and sum(gaps) == 12):
        raise ValueError("Invalid deadline encoding")
    due = []
    for g in gaps:
        due.append(r % 12)
        r += g
    return tuple(min((d - x) % 12 for d in due) for x in range(12))


def pilot(proposals):
    accepted, invalid = [], []
    for src, rows in proposals.items():
        for j, row in enumerate(rows):
            try:
                sig = deadline(row)
            except (TypeError, ValueError):
                invalid.append([src, j])
                continue
            accepted.append((src, j, (row[0], tuple(row[1])), sig))
    cases = {}
    for rule in ("none", "identical", "within", "global"):
        group = []
        for l in range(13):
            records = []
            for src, j, enc, sig in accepted:
                key = {"none": (src, j), "identical": enc, "within": (src, sig), "global": sig}[rule]
                records.append((src, key, sig[:l]))
            pairs = sorted(support(records))
            group.append({"prefix": l, "pairs": pairs, "cardinality": len(pairs)})
        cases[rule] = group
    sources = defaultdict(list)
    for src, j, enc, sig in accepted:
        sources[sig].append([src, j + 1])
    return {"rows": sum(map(len, proposals.values())), "valid": len(accepted),
            "invalid_zero_based": invalid, "policies": cases, "distinct": len(sources),
            "shared": sum(len(set(x[0] for x in group)) > 1 for group in sources.values()),
            "classes": [{"waits": s, "rows": ids} for s, ids in sorted(sources.items())]}
