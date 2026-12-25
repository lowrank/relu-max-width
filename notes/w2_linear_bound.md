# A linear lower bound on w2 for max_d (2026-12-24)

**Theorem.** Every ReLU network with two hidden layers of widths (w1, w2) that computes
max(x_1, …, x_d) exactly on R^d has

    w2 ≥ ⌊(d + 4)/3⌋        (for any w1).

Using only elementary facts (no Theorem 1), the same argument gives w2 ≥ ⌊d/3⌋ + 1.
Previously, the only lower bound we knew of was the constant one (w2 ≥ 3 for d ≥ 5, from Theorem 1).

## Notation
- σ(t) = max(t, 0).
- R1 is the class of functions computed by one hidden layer of any width:
  affine + Σ β_j σ(<u_j, x> + b_j).
- R1^h is the homogeneous part of R1: ℓ(x) + Σ β_j |<u_j, x>|. Its odd part ℓ is *linear*; its even
  part is E = Σ β_j |<u_j, x>|.
- For f: R^n → R, μ(f) is the least m with f = h + Σ_{k=1}^m c_k |g_k|, where h, g_k ∈ R1.
  (A network with w2 second-layer neurons has this form with m = w2, since σ(t) = (t + |t|)/2.)
- L_T = {x : x_i = max x for i ∈ T, x_j < max x for j ∉ T} is the set where the top tie is exactly T.
  B_T = −L_T is the set where the bottom tie is exactly T.
- V_T = {x : x is constant on T}, a linear subspace. B_T is a nonempty open subset of V_T.

## Lemmas (standard)
- **(H) Homogenization.** If max_d = h + Σ c_k |g_k| with h, g_k ∈ R1, then the same holds with
  every bias deleted. Divide by λ and let λ → ∞; max_d is 1-homogeneous. The same holds for networks:
  max_d = Σ_{k ≤ w2} c_k σ(G_k) with G_k ∈ R1^h.
- **(G) Germs.** If φ = h + Σ_{k≤m} c_k |g_k| (h, g_k ∈ R1) and q ∈ R^n, then for all small z:
      φ(q + z) = φ(q) + H(z) + Σ_{k : g_k(q) = 0} c_k |G_k(z)|,   H, G_k ∈ R1^h.
  Terms with g_k(q) ≠ 0 have constant sign near q, so they are R1 there.
- **(R) Restriction.** Composing with a linear map keeps the form and does not increase m. Hence
  μ(max_s) ≤ μ(max_d) for s ≤ d (set the extra coordinates equal to x_1).
- **(T) Top-tie germs.** If q ∈ L_T, then max_d(q + z) = max_d(q) + max_{i∈T} z_i for small z.
- **(J) Jump criterion.** An R1 function on a space V has the same gradient jump at almost every point
  of any hyperplane of V. max(y_a, y_b, y_c) jumps across {y_a = y_b} where y_a = y_b > y_c, and
  not where y_a = y_b < y_c. So max_3 is not R1 on any open set containing a triple-tie point.
  (Shorter, and the version formalized in Lean: by (G) the germ would be a homogeneous R1 function,
  whose odd part is linear; but max_3(z) − max_3(−z) = max_3 + min_3 equals 1 at e_a, e_b and e_a + e_b.)

## Main Lemma (antipodal strata)
Let m ≥ 1 and D be such that μ(max_D) ≥ m. Then μ(max_d) ≥ m + 1 for every d ≥ D + 3.

**Proof.** Suppose max_d = h + Σ_{k=1}^m c_k |g_k|. By (H) we may take h, g_k ∈ R1^h. Write
g_k = ℓ_k + E_k (linear + even). Fix T with |T| = D and three indices a, b, c ∉ T.

1. *Every g_k vanishes on L_T.*
   - Let q ∈ L_T and suppose g_k(q) ≠ 0 for some k.
   - By (G) and (T), max_{i∈T} z_i = H(z) + Σ_{k∈K} c_k |G_k(z)| for small z, with |K| ≤ m − 1. By
     homogeneity this holds for all z.
   - Restricting to z ∈ R^T (R) gives μ(max_D) ≤ m − 1, a contradiction.
2. *On B_T each g_k is linear: g_k = 2ℓ_k.*
   - Let x ∈ B_T. Then −x ∈ L_T, so 0 = g_k(−x) = −ℓ_k(x) + E_k(x), hence g_k(x) = ℓ_k(x) + E_k(x) = 2ℓ_k(x).
   - Therefore, for every x ∈ B_T,
         max_d(x) = φ(x) := h(x) + 2 Σ_k c_k |ℓ_k(x)|,   and φ ∈ R1.
3. *Contradiction.*
   - On B_T, max_d(x) = max_{j∉T} x_j.
   - Let x0 ∈ B_T have x0_T = 0, x0_a = x0_b = x0_c = 1, and all other coordinates 1/2.
   - Near x0 inside V_T we have max_d = max(x_a, x_b, x_c), which is not R1 near x0 by (J).
   - But it equals φ|_{V_T} ∈ R1(V_T) there. ∎

## Theorem (rank form)
μ(max_d) ≥ ⌊(d + 1)/3⌋ for d ≥ 3. The elementary version is μ(max_d) ≥ ⌊d/3⌋.

**Proof.**
- Base cases: μ(max_s) ≥ 1 for s ≥ 3, by (J); μ(max_s) ≥ 2 for s ≥ 5, by Theorem 1 (w2_theorem1.md,
  or the shorter proof in paper §3, sketched below).
- The Main Lemma then gives μ(max_d) ≥ m + 1 for d ≥ 3m + 2.
- Without Theorem 1, start from D = 3 to get μ ≥ m + 1 for d ≥ 3m + 3. ∎

## Theorem 1 for d = 5, short proof (paper, Proposition 3.1; formalized as `not_two_branch_max5`)
Claim: there are no A, B ∈ R1^h(R^5) with max_5(x) ∈ {A(x), B(x)} for all x. (If max_5 = h + c|g|
after (H), take A = h + cg, B = h − cg.)
1. *Free index.* A(z) − A(−z) = ⟨w_A, z⟩, B(z) − B(−z) = ⟨w_B, z⟩. Each w blocks at most two indices e
   (those with w = e_t + e_e for some t, which lie in its support). So some index, say 0, is free.
2. *Pairing.* Near q = (0, 1, 1, 1, 1/2), max(−x) = −x_0. If max = A at x and at −x, then
   ⟨w_A, x⟩ = x_i + x_0 for an argmax i: a proper hyperplane since 0 is free. Off ten such hyperplanes,
   W = max(x) + max(−x) is P = A(x) + B(−x) or Q = B(x) + A(−x), and P − Q = ⟨w_A − w_B, x⟩ =: λ.
   By density, (W − P)(W − Q) = 0 near q.
3. *One branch.* On each convex piece {±λ > 0} of the box, W − P is identically 0 or −λ (connectedness).
   So W − P ∈ {0, σ(−λ), −σ(λ), −λ} ⊂ R1^h on the box: W is R1 near q.
4. *Contradiction.* On the slice (0, 1 + y_1, 1 + y_2, 1 + y_3, 1/2), W = 1 + max_3(y), contradicting (J).
For d = 4, step 1 fails exactly for the identity max_4 = max(max(x_0,x_1), max(x_2,x_3)).

## Corollary (network form)
w2 ≥ μ(max_d) + 1 ≥ ⌊(d + 4)/3⌋.

**Proof.**
- By (H), max_d = Σ_{k≤w2} c_k σ(G_k) with G_k homogeneous. Since max_d(1) = 1, some G_k(1) > 0.
- Apply (G) at q = 1. That term is R1 near 1, and max_d(1 + z) = 1 + max_d(z). Hence
  μ(max_d) ≤ w2 − 1. ∎

Values: w2 ≥ 3 (d = 5), ≥ 4 (d ≥ 8), ≥ 5 (d ≥ 11), …, ≥ m + 2 (d ≥ 3m + 2).

## Remarks
- The mechanism is the antipodal trick again, now applied to strata. A bottom tie at x is a top tie at
  −x. Large top ties force every g_k to vanish there (induction). At the antipode, each g_k then equals
  twice its linear part. So the network is one-layer on the whole bottom-tie stratum, which max_d is not.
- **Sanity check** (stratacheck.py). On the exact (16,8) d = 5 network, the number of G_k vanishing on
  L_T is 2, 6, 6 for |T| = 3, 4, 5. The predicted lower bounds are 1, 1, 2, and some G_k is always > 0.
- **Loss.** Each extra term costs 3 coordinates. A "superadditivity" version, μ(max_{s+t}) ≥ μ(max_s) +
  μ(max_t), would give about 0.4·d using μ(max_5) ≥ 2. But it needs a genericity statement that can
  fail. In any case, arguments of this type stay linear: Ω(d²) would need a genuinely different idea.
- **Upper bounds** for comparison: w2 ≤ 3 (d = 4), ≤ 8 (d = 5, our network), ≤ 41 (d = 6, best found).
- **Novelty.** We found no growing lower bound on w2 in the literature earlier. Because the argument
  is short, this should be checked against Brunck–Hertrich–Rueß–Stade–Yehudayoff (arXiv:2610.28587)
  and related work before any claim is made.

## Comparison with the literature (primary sources re-read 2026-12-24)
Setting throughout: exact computation of max_d, real weights, exactly two hidden layers.

| Result | Quantity bounded | Bound |
|---|---|---|
| trivial | w2 | ≥ 2 |
| Theorem 1 (ours) | w2 | ≥ 3 for d ≥ 5 |
| this note | w2 (any w1) | ≥ ⌊(d+4)/3⌋ ≈ d/3; with a free one-layer skip term, or exact only on [0,1]^d, ≥ ⌊(d+1)/3⌋ |
| Lu, Zenodo 10.5281/zenodo.22728502, Thm 2.13 | w1 (exact on [0,1]^d, any finite w2, no skips) | ≥ C(d,2) − ⌊4d/3⌋ ≈ d²/2, d ≥ 4 |
| Safran, COLT 2026 / arXiv:2601.01417, Thm 2.1 (arXiv) = Thm 3 (PMLR) | max(w1, w2) (exact on [0,1]^d) | ≥ (1/8 − 1/(4d) − 1/(2d²))·d² |
| Zimmermann, arXiv:2610.26795, §5 | w1 with affine skips | Lu's bound extends; states that no growing lower bound for h2 = w2 is known |
| constructions | (w1, w2) | (6,3) at d = 4; (16,8) at d = 5 (ours); (17,41) at d = 6 (Myrisiotis, arXiv:2610.04256); caterpillar (C(d,2)+d+1, 3^(d−2)C_d − d(d−1)+2) = (O(d²), 2^O(d log d)), e.g. (16, 9702) at d = 5 |

How the results relate:
- **Different quantity.** Lu bounds the first width. Safran bounds the largest hidden width, via a graph on
  the first layer. A large w1 could absorb all of that cost, so neither bound says anything about w2.
  This note bounds w2 by itself. In total neurons or parameters it adds nothing new: Lu already gives
  d·w1 ≈ d³/2 first-layer weights.
- **Same exactness regime.** Safran–Reichman–Valiant (SODA 2024) show that two hidden layers of width d²
  suffice for arbitrarily good L2-approximation; Safran 2026, §1, states this. So no approximation-robust
  technique can push w2 past about d². The germ argument here uses exactness, as any such argument must.
  Exactness already matters for w1: L2-closure needs w1 ≈ d²/4 (Lu), while exact computation needs
  w1 ≈ d²/2.
- **Technique.** Lu and Safran count first-layer hyperplanes or ridges. This argument uses parity (the odd
  part of a one-layer function is linear) plus germs at tie strata. It sees the second layer, and it is
  specific to two hidden layers.
- **Gap.** The lower bound is about d/3, against exponential upper bounds. At d = 5, 3 ≤ w2 ≤ 8; at d = 6,
  3 ≤ w2 ≤ 41.
- **Other 2026 work, no w2 lower bounds:**
  - Brunck–Hertrich–Rueß–Stade–Yehudayoff, arXiv:2610.28587: every CPWL function needs only two hidden layers.
  - Wang–Basu, arXiv:2608.25221: MAX_5..MAX_8.
  - Rueß et al., arXiv:2607.21651: MAX_n for n ≤ 12.
  - Cheng, arXiv:2611.27018: integer weights; output multipliers.
