# A first improvement: w2 ≥ 3 for max_d, d ≥ 5 (draft, 2026-12-24)

Notation. σ = ReLU. R1 = functions computed by one hidden layer of any width:
affine + Σ_j a_j σ(<u_j,x> + b_j). Homogeneous R1 = linear + Σ_j a_j |<u_j,x>|.
W(x) = max x − min x (width), Mid(x) = (max x + min x)/2.
H_ab = {x_a = x_b}. C_pq = closed cone where argmax = p, argmin = q.

## Theorem 1
For d ≥ 5 there are no h, g ∈ R1 and c ∈ R with max_d = h + c|g|.
(False for d = 3, 4: max_4 = max(m01, m23).)

## Corollary
A two-hidden-layer ReLU network computing max_d exactly needs w2 ≥ 3 when d ≥ 5,
for every w1. (w2 = 1 is impossible since max_d takes both signs; w2 = 2 is excluded
below.) Known constructions give w2 = 3 for d = 3, 4 and w2 = 8 for d = 5.

## Proof of Theorem 1
0. Localize at 0. If g(0) ≠ 0 then max_d is R1 near 0, impossible (see 4). So the germs
   at 0 give max_d = max(A, B) or min(A, B) with A, B homogeneous R1. Write
   A = l_A + E_A (linear + even), same for B. Let U_A = {A = max_d}, U_B = {B = max_d};
   U_A ∪ U_B = R^d.
1. (Self-antipodal confinement.) If x, −x ∈ U_A then A(x) − A(−x) = 2 l_A(x) equals
   max x − max(−x) = max x + min x. On int C_pq, max + min = x_p + x_q, so
   U_A ∩ −U_A ∩ int C_pq is contained in a hyperplane unless 2 l_A ≡ x_p + x_q,
   which holds for at most one unordered pair {i, j}. Same for B with {k, l}.
   Let G = R^d minus (C_ij ∪ C_ji ∪ C_kl ∪ C_lk); G = −G.
2. (Pairing.) For a.e. x in G: x ∈ U_A ⇒ −x ∈ U_B, and then
   B(−x) = −min x gives B(x) = 2 l_B(x) − min x. Symmetrically on U_B.
   Hence ψ := E_A + E_B (an even R1 function) satisfies, a.e. on G,
       ψ = W + λ on U_A,   ψ = W − λ on U_B,   λ := l_B − l_A (linear).
   If λ ≢ 0, continuity forces U_A ∩ U_B ∩ G ⊂ Λ := {λ = 0}, so on each component of
   int(G) \ Λ we have W = ψ ∓ λ, i.e. W is in R1 there. (If λ ≡ 0, then W = ψ on G.)
3. (Jump criterion.) For an R1 function the gradient jump across a hyperplane H is the
   same at almost every point of H. W jumps by e_a − e_b at points of H_ab where x_a = x_b
   is the maximum (or the minimum), and by 0 where x_a = x_b is a middle value.
4. For d ≥ 5 and any excluded {i, j}, {k, l}, every pair {a, b} has both kinds of points
   in int(G): a max-tie point (min at some q with {a,q}, {b,q} not excluded) and a
   middle-tie point (max p, min q with {p,q} not excluded). This was checked by enumeration
   for d = 5..8 (comb.py) and is immediate in general. Pick {a, b} with H_ab ≠ Λ. Then by 2,
   W agrees with an R1 function near both points, contradicting 3. ∎
   For d = 4 the enumeration fails exactly for exclusions {0,1}, {2,3}, matching
   max_4 = max(m01, m23).

## w2 = 2 is impossible for d ≥ 5
max_d = c1 σ(g1) + c2 σ(g2) + b. Localize at 0. If some g_k(0) ≠ 0, the germ lies in
R1 + c|g|, excluded by Theorem 1. Otherwise c1 > 0 > c2 (else one sign), so the
homogeneous germ gives max_d = σ(G1) − σ(G2). On Q = {min x < 0 < max x} (open,
Q = −Q) we have G1 > 0, so max_d = G1 − G2 on {G2 ≥ 0} and max_d = G1 on {G2 ≤ 0}:
two homogeneous R1 pieces on Q. Steps 1–4 only use points of Q (take max-tie value > 0
and min < 0), so the same contradiction follows. ∎

## Toward growth (open)
- Germ reduction: at a generic point p of the stratum L_S = {x_S tied for max}, every term
  with g_k(p) ≠ 0 becomes R1. So max_{|S|} is represented with only the terms
  K(S) = {k : g_k ≡ 0 on L_S}; K(S) grows as S shrinks (up-set structure).
- Needed: (a) a C_m theorem: max_d ∉ R1 + m abs-terms for d ≥ D(m), via 2^m pieces,
  each with self-antipodal set confined to one midrange class; (b) a bound on how many
  strata L_T a single nonzero R1 function can vanish on. Together these would give
  w2 → ∞, and with D(m) polynomial, a polynomial lower bound.

## Structural theory (2026-12-24, later)

T1. Polytope form. Homogeneous R1 = h_Z − h_Z' + linear (Z, Z' zonotopes). A second-layer
neuron gives σ(h_P − h_Q) = h_{conv(P ∪ Q)} − h_Q. So w2 is the least m with
    Δ_d ≡ Σ_k ± conv(P_k ∪ Q_k)   in the Minkowski group of virtual polytopes, modulo zonotopes,
where P_k, Q_k are (translates of) zonotopes.

T2. Only one linear invariant survives. A continuous linear functional on support functions that
kills every segment |<u,x>| kills every even function, because the cosine transform is injective on
even functions, so segments span a dense subspace. Hence the only Minkowski-linear invariant modulo
zonotopes is the odd part f ↦ (f(x) − f(−x))/2. Any stronger lower bound has to be nonlinear, i.e. of
rank (secant) type. This is where the tensor-rank analogy is exact.

T3. Odd reduction (exact). Write g_k = E_k + ℓ_k (even part, linear part). Then
    Odd|g_k| = ψ(E_k, ℓ_k),   ψ(E, ℓ) := sgn(Eℓ) min(|E|, |ℓ|) = sgn(E) · clip(ℓ, −|E|, |E|),
using |a+b| − |a−b| = 2 sgn(ab) min(|a|,|b|). Since Odd(max_d) = Mid_d = (max + min)/2:
    w2(max_d) ≥ cr(Mid_d) := min{ m : Mid_d ∈ Lin + Σ_{k≤m} c_k ψ(E_k, ℓ_k) }   ("clip rank").
Checks: Mid_3 = (Σx − med_3)/2 and med_3 = (x1+x2)/2 + ψ(|x1−x2|/2, x0 − (x1+x2)/2), so cr = 1.
For d = 4 also cr = 1.

T4. Wall calculus for ψ. Let R = {|E| < |ℓ|} and S = ∂R = {|E| = |ℓ|} (Z(ℓ) and Z(E) lie inside
{|E| ≥ |ℓ|}, where ψ = sgn(E)ℓ is linear). On R, ψ = sgn(ℓ)E. So:
  - on every hyperplane H, ψ has wall weight a_H(E) · χ(x), with χ := sgn(ℓ) · 1_R (odd and
    piecewise constant, with jumps only along S);
  - in addition there are walls along the switching surface S, with jump sgn(ℓ)∇E − sgn(E)∇ℓ. This
    jump vanishes only where E ± ℓ is locally constant, i.e. where g(x) or g(−x) ≡ 0 on an open set.

Master equation. Mid has weight +½ on M_ab, −½ on N_ab, 0 on D_ab (units |e_a − e_b|). So:
  (i)   on H_ab:  ½(1_{M_ab} − 1_{N_ab}) = Σ_k c_k a_k^{ab} χ_k   (+ the pieces of the S_k that are flat in H_ab);
  (ii)  on every other hyperplane H:  0 = Σ_k c_k a_{k,H} χ_k   (+ flat S-pieces);
  (iii) off ∪H_ab, the switching walls of the S_k must cancel among themselves.
Here the χ_k are m fixed odd step functions on R^d. They do not depend on (a,b): only the scalars
a_k^{ab} do. So "Mid_d has clip rank m" says that C(d,2) prescribed step functions on the hyperplanes
H_ab all lie in restrictions of one m-dimensional space spanned by χ_1, …, χ_m, and the boundaries
S_k have to cancel by (iii).

Consequences / targets
  - Covering: the jump set of 1_{M_ab}, namely ∪_c L_abc (top triple ties), lies in ∪_k S_k. So each
    of the C(d,3) codim-2 strata L_abc lies in some switching surface.
  - Rigidity from (iii): with m = 1, S_1 lies in ∪H_ab ∪ {open zero sets of g(±x)}. This is the
    theory-level reason behind Theorem 1, which should be reprovable this way.
  - Conjecture A (growth): a switching surface S_k that obeys (iii) with at most m − 1 partners
    contains only O_m(d) of the strata L_abc "transversally". With the covering condition this
    would give cr(Mid_d) → ∞.
  - Flattening route (Strassen style): find a linear map Φ from odd PL functions to matrices with
    rank Φ(ψ(E,ℓ)) ≤ r for all E, ℓ, and rank Φ(Mid_d) ≥ R(d). Then w2 ≥ R(d)/r. Candidate: the
    matrix of weight jumps indexed by (hyperplane H_ab) × (codim-2 stratum L_abc ⊂ H_ab), using that
    ψ's jump on H factors as a_H(E) × (a jump of χ that depends only on the point).

## Strassen-style flattening (tried 2026-12-24)

Setup: max_d = b + Σ_{k≤w2} c_k σ(g_k) with g_k ∈ R1 (affine allowed). Let a_k^f be the wall weight of g_k
on H_f (constant along H_f, because g_k ∈ R1). At a point q with g_k(q) ≠ 0 for all k, σ(g_k) has weight
a_k^f · 1{g_k(q) > 0} on H_f near q.

Flattening. Put u_f := (c_k a_k^f)_k ∈ R^{w2} and s_q := (1{g_k(q) > 0})_k. At a test point p in the stratum
P_{M,e} (the pairs of a matching M tied, pair e on top, every pair f ∈ M passing through p):
    <u_f, s_p> = 1_{f=e}   for all f ∈ M.
This is a rank-one-per-term factorization (hyperplane data × point data), as in Strassen.

Lemma F (proved). If for some matching M of size t, every P_{M,e} (e ∈ M) contains a point where no g_k
vanishes, then {u_f}_{f∈M} is linearly independent, so w2 ≥ t. For t = ⌊d/2⌋ this gives w2 ≥ ⌊d/2⌋.
Using all strata (top pair e, all other coordinates tied), the conditions become a minrank problem on the
triangular graph T(d): diagonal 1, zero on disjoint pairs. That minrank is ≥ ⌊d/2⌋ (matchings) and
≤ χ(Kneser K(d,2)) = d − 2. So this flattening can never give more than linear in d. That is a barrier
for Ω(d²): a quadratic bound needs higher-order data (triple ties, codim 2).

The gap (degenerate terms). Lemma F needs P_{M,e} ⊄ ∪_k ∂{g_k > 0}. flatcheck.py checks this on the exact
(16,8) network for d = 5. The identity <u_f, s_p> = 1_{f=e} holds at every nondegenerate point, but 26 of the
30 strata (M,e) contain a term that is genuinely degenerate there: g_k = 0 on the stratum while g_k is not
identically zero nearby. For some strata all 6 terms are. So real constructions work exactly inside
the degenerate locus, i.e. through the zero-set mechanism, and Lemma F does not bite on them.
At a degenerate point the germ of such a term depends only on the transverse coordinates
y ∈ R^t (y_f = x_a − x_b), and these terms combine to Σ_{K_0} c_k σ(G_k(y)) ∈ R1(R^t),
a "null relation". A working flattening has to act on germs and bound the rank of these null relations.
