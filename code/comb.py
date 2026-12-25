# For excluded unordered pairs E1,E2 (argmax-argmin classes), count pairs {a,b} such that
#  (i) some max-tie point on H_ab lies in G: exists q != a,b with {a,q},{b,q} not excluded
#  (ii) some middle point on H_ab lies in G: exists p,q not in {a,b} distinct with {p,q} not excluded
from itertools import combinations
import sys
for d in range(3, 9):
    idx = range(d); P = [frozenset(c) for c in combinations(idx, 2)]
    worst = None
    for E1 in P + [None]:
        for E2 in P + [None]:
            ex = {e for e in (E1, E2) if e}
            good = [ab for ab in P
                    if any(q not in ab and all(frozenset((s, q)) not in ex for s in ab) for q in idx)
                    and any(frozenset(pq) not in ex for pq in combinations([i for i in idx if i not in ab], 2))]
            if worst is None or len(good) < worst[0]: worst = (len(good), ex)
    print(d, "min #usable pairs:", worst[0], "worst exclusion:", [sorted(e) for e in worst[1]])
