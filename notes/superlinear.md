# Toward a superlinear bound on w₂ — working notes (2026-12-24)

Goal: show w₂(max_d) = ω(d), or find out why the linear bound might be the truth.
Status: exploratory. Only items marked **proved** are theorems.

Notation as in the paper. After homogenization, a network exact on ℝ^d is max_d = Σ_{k≤w₂} c_k σ(G_k)
with G_k ∈ R1h. Write ℓ_k for the odd part of G_k. The tropical hyperplane is
𝒦 = ∪_{a<b} R_ab, where R_ab = {x_a = x_b ≥ x_l ∀l}. F_abc = {x_a = x_b = x_c > other x_l} is a
triple ridge.

## 1. Linear tests are exhausted (**proved**)

**Claim.** Let ν be a finite signed Borel measure on ℝ^d∖0 with ∫|x| d|ν| < ∞ and
∫ σ(⟨u,x⟩) dν(x) = 0 for every u. Then for every positively 1-homogeneous continuous f,
ν(f) = ½ ∫ (f(x) − f(−x)) dν(x).

*Proof.* Push ν to the sphere with density |x|; call the result ν̃. Testing ±u gives
∫ ⟨u,v⟩ dν̃ = 0 and ∫ |⟨u,v⟩| dν̃ = 0 for all u. The cosine transform is injective on even measures
(Schneider, *Convex Bodies*, §3.5), so the even part of ν̃ vanishes. Hence
ν(f) = ∫ f dν̃ = ½ ∫ (f(v) − f(−v)) dν̃(v). ∎

This extends paper Proposition 6.1 from finitely supported functionals to all measures. Any
argument that applies one linear functional to the network's output only sees parity. Beyond
⌈d/2⌉ an argument must **count neurons**: it has to use that there are only w₂ terms σ(G_k).

## 2. Polytope formulation (**proved**, elementary)

Every G ∈ R1h is h_A − h_B for zonotopes A, B (A translated). So σ(G) = h_{conv(A∪B)} − h_B, and

  h_Δ ≡ Σ_{k≤w₂} c_k h_{conv(A_k ∪ B_k)}   (mod support functions of zonotopes and linear functions),

where Δ is the standard simplex. Let ρ(P) be the least number of hulls conv(A ∪ B) of two
zonotopes that span h_P modulo zonotopes. Then ρ(Δ_d) ≤ w₂ ≤ ρ(Δ_d) + 2. Parity says that
conv(A ∪ B) is centrally symmetric up to a linear term on the hyperplane (c_A − c_B)^⊥, where
c_A, c_B are the centres. The simplex is not centrally symmetric on any subspace of dimension
> d/2.

## 3. Kink accounting: where the nonlinear information is

- max_d has kinks only on 𝒦, with jump e_a − e_b across R_ab.
- σ(G) has two kinds of kinks: those of G (constant along each hyperplane of G), present only
  on {G > 0}; and the zero set Z(G), with jump ∇G.
- On a hyperplane H_ab = {x_a = x_b} of the first layer, at a generic point x the total jump
  coefficient is Σ_k c_k J_k(x). Here J_k = β_k 1[G_k > 0] + (σ(π_k+β_k) + σ(−π_k)) 1[G_k ≡ 0 near x],
  where β_k is the kink coefficient of G_k along H_ab (constant on H_ab) and π_k is the normal slope
  of G_k on the zero region. **Requirement:** Σ_k c_k J_k = 1_{R_ab} on H_ab.
  So the indicator of the cone R_ab (an AND of d − 2 conditions x_c < x_a) must be assembled from
  the positivity and zero sets of the G_k restricted to H_ab.
- At a generic point q of F_abc the germ of max_d is max(z_a,z_b,z_c), a "tripod". The germ of the
  network is R1h plus Σ_{G_k(q)=0} c_k σ(Γ_k), where each Γ_k lives on the 2D quotient ℝ^d/S_abc,
  S_abc = {x_a = x_b = x_c}. **Requirement:** at least one neuron *serves* F_abc, i.e. σ(Γ_k) ∉ R1h.
  This needs Z(G_k) ⊇ F_abc locally, and Z(G_k) must bend there at a hyperplane of G_k that contains
  S_abc.

## 4. Covering bounds by themselves stay linear

Let τ(d) be the largest number of triple ridges a single neuron can serve. Then
w₂ ≥ C(d,3)/τ(d). The same holds at level t: a t-ridge F_T needs at least μ(max_t) ≥ ⌈t/2⌉ − 1
serving neurons.

**Star neurons** (**proved**, direct computation). For a partition B ⊔ C of the indices other than 0,

  N_{0,B,C} = σ( Σ_{b∈B} σ(x_b − x₀) − Σ_{c∈C} σ(x_c − x₀) ).

At F_{0bc} with b ∈ B, c ∈ C, all other σ(x_l − x₀) vanish nearby, and the germ is
σ(σ(t_b) − σ(t_c)) = max(0, t_b, t_c) − σ(t_c), with t_l = z_l − z₀. That is exactly the max₃ tripod
modulo R1h. So one neuron serves |B||C| ≈ d²/4 triple ridges, and τ(d) ≥ ⌊(d−1)²/4⌋.
Hence the covering bound C(d,3)/τ(d) is at most about 2d/3. If τ(d) = (1/4 + o(1))d², covering
would improve the constant from 1/2 to 2/3. It cannot give a superlinear bound. Stars at level t
plausibly serve Θ(d^{t−1}) t-ridges (not checked), which would make the level-t covering bounds
linear as well.

Exact values in the *braid model* (first-layer hyperplanes x_a = x_b and x_a = 0 only), counting
only neurons that vanish on all of F_abc (scratch computation, not in `code/`):
- d = 4: τ = 4 of 4. The neuron is σ(m₀₁ − m₂₃), as in the max₄ identity.
- d = 5: τ = 6 of 10.
- d ≥ 5: no braid-model G vanishes on every triple ridge.

**Consequence.** A superlinear proof must use that a neuron serving many ridges also creates
non-R1h *errors* elsewhere, which other neurons must cancel. For example, N_{0,B,C} has a kink on
H_{0b} that is present only where all x_c (c ∈ C) lie below x₀. It is not constant along H_{0b}, so
it must be cancelled.

## 5. What the exact small identities look like

The 6-term identity for max₅ in `code/` (verified exactly) uses:
- ½|m₀₁ − m₂₃|, a matching difference as in max₄;
- ¼|m₀₃ − m₃₄| and ¼|m₁₄ − m₂₄|, star differences;
- three 4-term differences, e.g. −¼|m₀₃ − m₁₂ + m₁₄ − m₃₄|.

The 39-term identity for max₆ (dihedral symmetry imposed) starts with six matching differences
(1/6)|m_ab − m_cd| and continues with 4-term differences.

## 6. Plan

1. **Error accounting (main line).** Define the defect of σ(G): its part outside R1h, as a weighted
   fan modulo full hyperplanes with constant weight. The defect of max_d lives on 𝒦. Show that the
   defects of neurons serving many ridges have large mass off 𝒦, and that cancelling it costs
   neurons. This is where an entropy or counting argument over the chambers (orderings) could
   enter.
2. **Braid model first.** If the first layer is the braid arrangement, everything is linear on
   Weyl chambers, and the requirements of §3 become combinatorial on S_d. A superlinear lower bound
   there would be a genuine partial result. Lu's bound w₁ ≥ C(d,2) − ⌊4d/3⌋ suggests that most of
   these hyperplanes are needed. The braid model forbids all others, so it is a restriction.
3. **Testbed d = 5.** Prove μ(max₅) ≥ 3. That would be the first use of nonlinear information,
   combining the odd-d extremal shape (V = {s₀₁ = s₂₃, x₄ = s/2 + a y₁ + b y₂}, |a| + |b| ≤ 1) with
   the tripod requirements at the triple ridges.
4. **Sanity check of "linear is the truth".** Search for representations with O(d) neurons built
   from stars plus few correction neurons, d = 6, 7, 8. If the corrections always need ≳ d² neurons,
   that supports a quadratic conjecture and suggests what to prove.

## 7. The braid model as set functions (2026-12-25)

Braid model: every first-layer hyperplane is some x_a = x_b (plus linear terms). This is a
restriction; Lu's w₁ ≥ C(d,2) − ⌊4d/3⌋ says most braid hyperplanes must occur, not that others
cannot.

**Dictionary (proved, elementary).** A continuous function, linear on every Weyl chamber and
positively homogeneous, is the Lovász extension L(f) of a set function f with f(∅) = 0. On the
chamber x_{π1} ≥ … ≥ x_{πd}, with S_i = {π1,…,πi},

  L(f)(x) = Σ_{i<d} (x_{πi} − x_{π(i+1)}) f(S_i) + x_{πd} f([d]).

- max_d = L(OR), with OR(S) = 1 for S ≠ ∅. Möbius coefficients: \hat{OR}(U) = (−1)^{|U|+1}.
- x_a = L(s_a) and m_ab = max(x_a, x_b) = L(OR_ab). So braid R1h = L(Q), where Q is the space of
  quadratic multilinear polynomials in the indicators s_a, without constant term.
- **Diagonal reduction.** Braid-R1h functions satisfy G(x + t1) = G(x) + t·G(1). In the germ at a
  diagonal point t1, a neuron with g([d]) ≠ 0 becomes an R1h term, and a neuron with g([d]) = 0 is
  unchanged. So WLOG every neuron has g_k(∅) = g_k([d]) = 0. Then L(g_k^±) ≥ 0.
- **Positive parts.** σ(L(g)) = L(g₊) − min(L(g₊), L(g₋)), because L is linear and
  σ(a − b) = a − min(a, b).
- **Exactness splits in two.** max_d = L(h) + Σ c_k σ(L(g_k)) if and only if
  - (I) OR = h + Σ c_k (g_k)₊ as set functions (evaluate at the rays 1_S, where every min vanishes);
  - (II) Σ c_k min(L((g_k)₊), L((g_k)₋)) ≡ 0.

  On a chamber, min(L(g₊), L(g₋)) is nonzero only if the chain values g(S_1), …, g(S_{d−1}) take
  both signs ("g is mixed on π"). It is a single fold along {Σ y_i g(S_i) = 0}. So (II) says: on each
  chamber, the mixed neurons split into classes whose chain vectors are proportional up to sign,
  with Σ c_k |λ_k| = 0 in each class.

**(I) alone is cheap (proved).** Without the diagonal reduction, take g_j(S) = |S|(j − |S|),
j = 2, …, d−1. Put k = |S|. Then [k ≥ 1] lies in span{k, k², (k(j−k))₊}, triangularly, so the ray
identity (I) holds with d − 2 neurons. These neurons are mixed on every chamber and violate (II).
**So any superlinear bound in the braid model must use the cancellation condition (II).**

**Lemma (chain-consistent neurons are low-degree).** Let g be a quadratic set function on 2^[m]
(constant term allowed) such that no chain contains sets where g has opposite signs. If m ≥ 5,
then \hat{g₊}([m]) = 0.
- Status: **known** — see §8. Grillo–Hertrich–Loho prove it in the reduced setting
  g(∅) = g([m]) = 0: m = 5 is their Prop. B.2, and m ≥ 7 is their Prop. 4.6 with k = 2. The
  MILP (scratch `chainmilp.py`: max |\hat{g₊}([5])| = 0, with or without g([5]) = 0, and also 0
  at m = 6) was only a sanity check. For networks, the reduced case is all one needs, by the flag
  lemma of §8.
- m ≥ 6 follows by induction (proved). For e ∈ [m],
  \hat{g₊}([m]) = \hat{(g^{(e)})₊}([m]∖e) − \hat{(g|_{[m]∖e})₊}([m]∖e), with g^{(e)}(S) = g(S ∪ e).
  Both are chain-consistent quadratics on m − 1 elements. A nonzero constant term forces one sign
  everywhere, and then the coefficient is 0.
- **Hand proof when singletons, or co-singletons, take both signs (all m ≥ 5).** Say
  g({a}) > 0 > g({b}), and let W = [m]∖{a,b}. Every set containing a and b is comparable to both
  singletons, so g = 0 there. Splitting the cube along a and b gives
  \hat{g₊}([m]) = \hat{F₀}(W) − \hat{F_a}(W) − \hat{F_b}(W) + \hat{F_ab}(W), with F_A(S) = g₊(A ∪ S).
  - F_ab = 0.
  - F_b = 0, since g ≤ 0 above {b}.
  - F_a is affine, since g ≥ 0 above {a} and vanishing above {a,b} makes g(a ∪ S) affine in S.
  - Vanishing above {a,b} also kills all products s_x s_y with x, y ∈ W, so g is linear on 2^W. A
    linear function with no sign change along chains is one-signed or c(s_p − s_n); its positive
    part has degree ≤ 2.

  So every term vanishes once |W| ≥ 3. The co-singleton case follows by complementation
  S ↦ [m]∖S, which multiplies \hat{g₊}([m]) by (−1)^m. At m = 4 the same computation shows that
  the only such g with a nonzero coefficient is c(OR_ax − OR_by), the max₄ neuron. The remaining
  case (singletons and co-singletons each weakly one-signed) rests on the m = 5 MILP.
- At m = 3, 4 the coefficient can be nonzero: the tripod, and the max₄ neuron
  (s₀ − s₁)(s₃ − s₂) ~ |m₀₁ − m₂₃|.

**Consequence** (in effect GHL Thm. 5.2; see §8). \hat{g₊}(U) depends only on g restricted to 2^U. So in any braid-model
representation, OR's Möbius coefficients on all sets of size ≥ 5 come from neurons that are mixed
on a chain inside 2^U, that is, on a chamber with U on top. Those neurons must cancel each other
chamber by chamber, by (II). Every exact representation needs sign-changing neurons once d ≥ 5.

**How the d = 5 identity cancels** (scratch `cancel5.py`, exact arithmetic).
- g₁, g₂, g₃ are chain-consistent: OR-type, as in max₄.
- g₄, g₅, g₆ are mixed on 8, 8 and 16 chambers. Each of the 16 chambers carries exactly two mixed
  neurons, which cancel: g₆ with g₄ on 8 chambers, and with g₅ on the other 8.
- The degree-5 coefficient is carried by this closed three-neuron system.

**How the d = 6 identity cancels** (`code/milp_6_dih_24`, scratch `cancel6.py`).
- 33 of the 39 neurons are mixed; the 6 chain-consistent ones are the matching differences.
- Every one of the 720 chambers carries mixed neurons: 2, 4, 6, 8, 10 of them on 48, 216, 288, 120
  and 48 chambers.
- The cancellation graph (neurons joined when they cancel on a common chamber) is connected, with
  all 33 mixed neurons in one component. Each mixed neuron is mixed on 96 to 192 chambers.

Compare d = 5: 3 mixed neurons on 16 of 120 chambers. This identity was found with dihedral symmetry
imposed and need not be minimal, but the "ghost kinks" that must cancel visibly proliferate.

**Next.** Quantify (II). How many chambers can two non-proportional quadratics share proportionally
along the chain? What does a neuron with content at many 5-sets force on the sheets of its partners?
The aim is a cascade: partners of useful mixed neurons are themselves mixed elsewhere, so they need
further partners.

## 8. Tools for the cancellation condition (II) (2026-12-25, later)

**Literature: the Lemma of §7 is known.** Grillo, Hertrich and Loho, *Depth-bounds for neural
networks via the braid arrangement* (NeurIPS 2025; arXiv:2502.09324). They call a network
ℬ-conforming if every neuron, in every layer, computes a function linear on every braid chamber.
For a second-layer neuron this is our "chain-consistent". Their dictionary F(S) = f(1_S), with
basis max_{i∈M} x_i, is the one in §7.
- Prop. B.2 (rank 5): F ∈ ℱ(2) ∩ 𝒞 ⇒ F₊ ∈ ℱ(4). This is our Lemma at m = 5 in the reduced
  setting, since their ℬ⁰₄ is B₅ modulo 1. Their proof also reduces to singletons of both signs,
  our Case A.
- Prop. 4.6: F ∈ ℱ(k) ∩ 𝒞 on an interval of rank ≥ k² + k + 1 ⇒ ⟨α, F₊⟩ = 0. For k = 2
  this covers m ≥ 7.
- Thm. 5.2: no conforming 2-hidden-layer network computes max{0, x₁, …, x₄}, which is max₅.
- Thm. 4.8: ℓ conforming layers reach degree at most 2^{2^ℓ−1}, so conforming networks need depth
  Ω(log log d).
- Their conclusion leaves non-conforming networks open. **Our braid model is the first such case:
  conforming first layer, arbitrary second layer.** Condition (II) is exactly what their method
  does not see. Width is not discussed there.

**Flag restriction lemma (proved).** Let max_d = H + Σ_k c_k σ(L(g_k)) be a reduced braid-model
identity, with g_k(∅) = g_k([d]) = 0. Take U ⊆ [d] and an ordering ρ = (ρ₁, …, ρ_r) of [d]∖U. Put
F_j = U ∪ {ρ₁, …, ρ_j} and N(U,ρ) = {k : g_k(F_j) = 0 for j = 0, …, r−1}. Then

  max_U ≡ Σ_{k∈N(U,ρ)} c_k σ(L_U(g_k|_{2^U}))  (mod braid-R1h on R^U),

and every g_k|_{2^U} is reduced.

*Proof.* Let p = Σ_{j<r} t_j 1_{F_j} with t_j > 0 generic. Near p, max_d(p + εz) = max_d(p) +
ε max_U z_U. Since L(g)(p) = Σ_j t_j g(F_j), it vanishes for generic t iff k ∈ N(U,ρ); the other
neurons are affine near p, and so is H's contribution modulo braid-R1h(U). For k ∈ N(U,ρ), Abel
summation on a chamber refining the flag gives

  L(g_k)(p + εz) = ε Σ_j L_{B_j}(Δ_j g_k)(z_{B_j}),

where B₀ = U, B_j = {ρ_j}, Δ_j g(S) = g(F_{j−1} ∪ S), and Δ₀ g_k = g_k|_{2^U}. Set z = 0 off U and
use homogeneity. ∎
- Checked on both exact identities for every genuine flag with |U| = 3, 4 (scratch
  `flagcheck.py`: 25 flags at d = 5, 150 flags at d = 6). (I) and (II) hold for every restricted
  network. Every neuron there lies in span{m_ab}, so it vanishes on all co-singletons, and the
  case |U| = d − 1 is automatic.
- **Corollary (with GHL Thm. 5.2).** For every 5-set U and every ordering ρ of the rest, N(U,ρ)
  contains a neuron that is mixed on a chain of 2^U, and its cancellation partners on that chain
  are in N(U,ρ) as well. Coarser flags give the same statement for larger sub-networks; for
  example N(U) = {k : g_k(U) = 0} is the face U.

**Flag counting stays linear: stars.**
- g vanishes on every flag above U iff every quadratic term touches U and the linear terms outside
  U are compensated: g = g_U − Σ_{b∈U} (1 − s_b) Σ_{c∉U} q_bc s_c. Equivalently,
  L(g) = L(g_U) − Σ_{b∈U, c∉U} q_bc (x_c − x_b)₊.
- A star at center b is G = Σ_c w_c (x_c − x_b)₊, that is g = (1 − s_b)ψ with ψ = Σ w_c s_c.
  - It lies in N(U,ρ) for every U ∋ b and every ρ.
  - Its content at U is −\hat{ψ₊}(U∖b), the top coefficient of a linear threshold on |U| − 1
    elements, which is generically nonzero.
  - It is mixed once w has three nonzero weights of suitable signs. With two weights,
    m_ac − m_bc, it is chain-consistent.
- So one star covers a fraction |U|/d of all flags, and counting flags (or faces) cannot beat
  w₂ ≳ d. This is §4's linear barrier in the braid model.
- A superlinear bound must show that the sheets of mixed stars, and their relatives, cannot be
  cancelled cheaply.

**Wall-crossing calculus (proved, elementary).** Write g = Σ α_a s_a + Σ q_ab s_a s_b, so that
L(g) = Σ α_a x_a + Σ q_ab min(x_a, x_b). G_C denotes the linear function that equals G on chamber C.
1. **Crossing rule.** Crossing the wall x_a = x_b from C to C′ changes G_C by ±q_ab (x_a − x_b).
   So if G = λH on C, then G = λH on C′ iff q^g_ab = λ q^h_ab.
2. **Ratio rigidity.** If G ∥ H on adjacent chambers C, C′ and H is mixed on C, the ratio is the
   same on both. Otherwise H vanishes on the common facet, so H_C ∝ x_a − x_b, which has one sign
   on C.
3. **Vanishing regions are orientation classes.** f vanishes on the chain of π iff
   α^f_c + Σ_{b before c} q^f_bc = 0 for every c. This depends only on the orientation that π
   induces on Γ_f = supp q^f. So {π : G = λH on π} is a union of classes "linear extensions of an
   acyclic orientation of Γ_{h−λg}". Inside a class one moves by swapping adjacent non-edges,
   which is rule 1 again.
4. **Sheet propagation.** If g is mixed on π, its sheet crosses facet i (swapping π_i and
   π_{i+1}) iff the chain values without g(S_i) still take both signs. Then g is also mixed on the
   neighbouring chamber.
5. **Local balancing.** Take a generic point p of (sheet ∩ facet). Every neuron whose zero set
   passes through p transversally gives an edge (upper slope, lower slope) of a bipartite
   multigraph, with weight c_k|u_k|. By (II) on both sides, the weights at every vertex sum to 0.
   - So a class can split across a wall only if at least four transversal neurons pass through p:
     either one class of four splitting into two pairs, or a 4-cycle.
   - In particular, a closed system of at most 3 neurons never splits: each class is constant
     along each sheet component.
6. In a closed pair, balance c_g + c_h|λ| = 0 fixes |λ| globally; only the sign can change between
   sheet components.
- Checked on the d = 5 identity (scratch `sheets.py`). Sheets propagate as in rule 4. Every sheet
  component spans 2 chambers and has one partner with constant ratio. q^{partner}_ab = λ q^g_ab
  holds on every wall type crossed.

**The d = 5 closed system is a linear triangle.** In the 6-neuron identity g₃ = g₄ + g₅ as
functions. With X = G₄ and Y = −G₃, the three mixed neurons contribute −¼ T(X,Y) + linear, where

  T(X,Y) = σ(X) + σ(Y) − σ(X+Y) = min(σ(X), σ(−Y)) + min(σ(−X), σ(Y)).

- T is conforming iff, on every chamber where X, Y or X+Y changes sign, X and Y are proportional
  with ratio ≥ 0.
- In the identity, X ≡ 0 or Y ≡ 0 on each such chain: X ≡ 0 on 8 and Y ≡ 0 on the other 8.
- Then T = L(t) with t = min(x₊, y₋) + min(x₋, y₊). Here t is supported on sets where x and y have
  opposite signs. On the cone 2^S ∪ [S, [n]] of such a set S, t equals x or −y.
- Exact check: t is supported on six sets, {0,4}, {1,4}, {2,4}, {3,4}, {0,3,4} and {1,2,4}, and
  \hat t([5]) = −2.
- A closed pair (G, H) with G = H on its sheets is the same thing as a triangle with one
  conforming side: σ(G) − σ(H) = T(G, −F) − σ(−F) with F = G − H, and F ≡ 0 on the sheets.
- The d = 6 identity is not only triangles. Its 39 neurons span an 11-dimensional space, with 19
  three-term linear relations involving 15 neurons.

**A program: content degree of closed systems.**
- Call a set K of neurons *closed* if, on every chamber, each class of mixed neurons lies in K or
  avoids it. The sum over K is conforming: Φ_K = L(D_K) with D_K = Σ_K c_k (g_k)₊.
- The mixed neurons split into closed components, and conforming neurons have no content of
  degree ≥ 5 (GHL). So OR's coefficient at [d] comes from a single component.
- Let f(r) = max{|U| : \hat{D_K}(U) ≠ 0, K closed, |K| ≤ r}. Then

    w₂(braid model) ≥ min{r : f(r) ≥ d}.

- What is known about f:
  - f(1) = 4 (GHL).
  - f(3) ≥ 5 (the triangle).
  - f(33) ≥ 6 (the d = 6 identity has a single closed component).
  - f(2) is open. Four 30-minute exact-search runs (scratch `pairmilp.py`) found nothing above 0
    but proved nothing. The same big-M formulation cannot find the known triangle, so this is
    no evidence either way.
- Without (II) the analogous quantity grows linearly in r ("(I) alone is cheap"), so a bound
  f(r) = o(r) has to use (II). Such a bound would be the non-conforming analogue of GHL's
  recursion k ↦ k² + k.
- First test cases: does a triangle ever have content of degree 6 (is f(3) = 5)? Can closed
  pairs carry degree 5?
- Exact-search MILPs for these questions in big-M form are too weak to decide anything. At n = 5
  the triangle search did not even recover the known triangle in 500 s. So these need proofs.

**Next.**
1. Prove f(2) = 4, using the reduction to triangles with a conforming side and GHL's witness
   sets X^±.
2. Bound the degree of triangle gadgets: t lives on the "opposite-sign" sets, and on their cones
   t is quadratic. The hope is a GHL-type recursion in which content of degree n forces a
   sub-triangle of rank n − O(1) on a smaller support.
3. Then splits: by rule 5 a split needs four neurons through one codimension-2 locus. Counting
   these loci against the content they must produce is the cascade of §7.

## 9. An entropy–combinatorial route to Ω(d²) in the braid model (2026-12-25, later)

The idea: flag counting (§8) fails only because of *cheap* neurons, stars and linear forms,
which serve a fraction ~|U|/d of all flags. Two statements would then give d²:
- (L), local: cheap neurons alone cannot carry degree-5 content.
- (C), coverage: every other neuron serves only O(1/d²) of the flags. This is where entropy and
  anti-concentration enter.

**Definitions.** Restricted to 2^U, a neuron is *cheap* if it is
- not mixed, or
- a star Σ_{c∈U} w_c (x_c − x_b)₊ with b ∈ U, or
- linear, Σ_{a∈U} α_a x_a.

For |U| = 5, take a uniformly random flag (U, ρ). Let V_g be the event g ∈ N(U,ρ), and Q_g the
event that g|_{2^U} is not cheap.

**(L)** (**proved, §10**) Every braid-model network for max₅ contains a mixed neuron that is neither a star nor
linear. Equivalently, a cancelling (closed) system of stars and linear neurons has no degree-5
content.

**(C)** There is an absolute C with P(V_g ∩ Q_g) ≤ C/d² for every reduced quadratic g on [d].

**Theorem (conditional; proved).** (L) and (C) imply w₂ ≥ d²/C for braid-model networks.

*Proof.*
1. Fix a flag (U, ρ). By the flag lemma, N(U,ρ) restricted to U is an exact braid network for
   max_U.
2. Its mixed neurons split into closed components. Conforming neurons have no degree-5 content
   (GHL), and OR's coefficient at U is ±1, so some component carries content.
3. By (L), that component contains a neuron k with V_{g_k} ∩ Q_{g_k}.
4. Averaging over flags gives Σ_k P(V_{g_k} ∩ Q_{g_k}) ≥ 1. With (C), N ≥ d²/C. ∎

**Evidence for (L): an exact LP** (scratch `starlp.py`). With a finite dictionary of neurons,
(II) and the degree-5 content are linear in the coefficients. So "max content subject to (II)"
is an LP.

| dictionary | neurons | max degree-5 content |
|---|---|---|
| stars + linear, weights in [−1,1] | 195 | 0 |
| stars + linear, weights in [−2,2] | 1495 | 0 |
| stars + linear, weights in [−3,3] | 6245 | 0 (≈10⁻¹¹) |
| [−2,2] plus the two non-star neurons of the d = 5 identity | 1497 | 2, using both |

**Structure behind (L)** (proved first step; hand proof still open).
- On the region R_β where x_β is the minimum, a star centred at β equals the linear form
  w − (Σw)e_β, and stars centred elsewhere do not depend on x_β.
- Cancelling the kinks in the x_β direction pairs each linear neuron α (with α_β ≠ 0 and α₋β of
  both signs) with the star S_{β,α₋β} = Σ_c α_c (x_c − x_β)₊, with opposite coefficient. The
  converse pairing also holds when Σw ≠ 0.
- In the generic case the system is therefore Σ_α c_α Γ_α, with
  Γ_α = σ(⟨α,x⟩) − Σ_{β∈B(α)} σ(S_{β,α₋β}). On each chamber, σ(⟨α,x⟩) cancels against the star
  centred at the lowest element of supp α.
- Γ_α depends only on x_{supp α}, so only full-support α can contribute top content. But a
  single full-support gadget has nonzero content: −6 for every full-support α ∈ [−3,3]⁵ tested.
- So the vanishing must come from the cancellation, between gadgets, of the partial stars on
  chambers where β is not the minimum. Supports of size 3 are closed on their own.

**(C) is the entropy part.** Write g = Σ α_a s_a + Σ q_ab s_a s_b and Γ = supp q. Given U, set
W = [d]∖U and β_c = α_c + q(U,c). Then V means: g(U) = 0, and every new element c = ρ_j satisfies
β_c + Σ_{b∈W before c} q_bc = 0 (the last step is automatic).
- *Chain rule.* P(V | U) = E_tilt[Π_j Z_j/|W_j|]. Here Z_j counts the remaining elements that
  satisfy their condition at step j, and the expectation is over the process that picks
  uniformly among those.
  - If c is adjacent to ρ_j, it fails at step j or at step j+1.
  - So consecutive failure counts are at least deg(ρ_j → later).
- *Lemma 1 (proved).* Let I ⊆ W be a set of non-isolated vertices of Γ_W, pairwise at distance
  ≥ 3. Then P(V | U) ≤ (2/3)^{|I|}.
  - Proof: realise ρ by i.i.d. uniform labels. The conditions at the c ∈ I depend on disjoint
    sets of labels, so they are independent.
  - Given the neighbours' labels, the condition at c holds on a set of gaps with no two adjacent,
    since consecutive partial sums differ by some q ≠ 0. That is at most ⌈(D+1)/2⌉ of the D+1
    exchangeable gaps, so probability ≤ 2/3.
- *Lemma 2 (proved).* If c ∈ W is the centre of an induced star with D leaves in Γ_W, every
  leaf's order relative to c is forced. So P(V | U) ≤ 1/(D+1).
- *(C) for star-supported neurons (proved, C = 20).* Suppose Γ ⊆ star(b).
  - If b ∉ U, g|_U is linear: cheap.
  - If b ∈ U, put δ_c = α_c + q_bc. V forces δ_x = 0 on W (the last element too, via
    g(U) = g([d]) = 0). Non-cheap needs some δ_e ≠ 0 with e ∈ U∖b; otherwise α_b = 0 and g|_U
    is a star.
  - So P(V ∩ Q) ≤ P(b, e ∈ U) ≤ 20/d².
- *General (C), plan.*
  - Lemmas 1–2 together with the chain rule should give a stability statement: if
    P(V | U) ≥ d^{−o(1)}, then Γ_W is a bounded union of induced stars plus O(1) vertices.
  - Averaging over U, a neuron with P(V) ≫ 1/d² then has Γ ⊆ edges at O(1) "centres", plus a
    junta.
  - Q forces a second special vertex (a second centre, a defect, or a junta vertex) into U, at a
    cost of O(1/d) beyond the first.
  - The sharp form of the stability step looks like a Kahn–Kim graph-entropy bound for linear
    extensions of the forced orientation.

**Status.** Ω(d²) in the braid model now reduces to:
- (L), a finite statement on five elements, with strong LP evidence (**proved in §10**);
- (C), an anti-concentration/entropy lemma for random flags, proved for star-supported neurons.


## 10. (L) is proved: a certificate for the cancellation (2026-12-25, later)

**Theorem L.** A closed system of stars and reduced linear neurons on [5] (conforming neurons
allowed as well) has degree-5 content 0. Hence every braid-model network for max₅ has a mixed
neuron that is neither a star nor linear. With §9, braid-model w₂ ≥ d²/C now follows from
**(C) alone**.

**Chain vectors.** For a chamber π = (π₁, …, π₅) put S_j = {π₁, …, π_j} and
v_g(π) = (g(S₁), …, g(S₄)) ∈ R⁴. On π, L(g) is the linear form with these chain values. So:
- two neurons are proportional on π iff their chain vectors are;
- a neuron is mixed on π iff v_g(π) has entries of both signs.

Condition (II) says: on each π, for each line ℓ ⊂ R⁴, the mixed neurons with v_k(π) = λ_k u ∈ ℓ
satisfy Σ c_k |λ_k| = 0.

**Certificate lemma (trivial).** Suppose Y : R⁴ → R is even and 1-homogeneous
(Y(λv) = |λ|Y(v)), vanishes on non-mixed vectors, and satisfies

  (★) content(g) = Σ_{π∈S₅} Y(v_g(π)) for every g in a class 𝒦.

Then every closed system built from 𝒦 and conforming neurons has content 0.

*Proof.* Conforming neurons have content 0 (GHL), and Y vanishes on all their chains. So
Σ_k c_k content(g_k) = Σ_π Σ_ℓ Y(u_ℓ) · Σ_{k∈ℓ} c_k|λ_k| = 0. ∎

**The certificate.** Y(v) = κ(sgn v) · |first nonzero entry of v|, where κ depends only on the
sign pattern (mod ±), and κ = 0 on non-mixed patterns.
- *Generic patterns.* Suppose v₁ ≠ 0 and there are no zeros before the last nonzero entry v_m.
  Then κ is linear in the indicators:

    Y(v) = (v₁/24) · Σ_{j≤m} c_j^{(m)} [v_j > 0],
    c^{(4)} = (1, −6, 9, −4),  c^{(3)} = (3, −6, 3),  c^{(2)} = c^{(1)} = 0.

  Each c^{(m)} sums to 0, so Y is even and vanishes on non-mixed chains.
- *Leading zero* (v₁ = 0): Y = 0.
- *Interior zeros* (a zero followed by a later nonzero entry): an explicit table of 7 values,
  free up to 3 parameters (code/verify_L.py, K24).

**Proof of (★) in the generic case (by hand).** Two tools.
- *Euler.* If f is additive on a down-closed family, then
  σ(f(S)) = Σ_{a∈S} f({a}) [f(S) > 0] there.
- *Counting.* #{π : π₁ = a, S_j = S} = (j−1)!(5−j)!.

1. *Linear α, all proper subset sums nonzero.* Write Σ_k = Σ_{|S|=k} σ(α(S)). Then

     Σ_π Y = (1/24) Σ_j c_j^{(4)} (j−1)!(5−j)! Σ_j = Σ₁ − (3/2)Σ₂ + (3/2)Σ₃ − Σ₄.

   Complementation, σ(α(Sᶜ)) = σ(−α(S)) = σ(α(S)) − α(S), together with Σ_{|S|=k} α(S) = 0,
   gives Σ_k = Σ_{5−k}. So Σ_π Y = 0.
   - The same symmetry gives content(α) = −content(α) = 0. *Linear neurons have no top content
     in odd dimension.*
2. *Star (b,w), all w(S) ≠ 0.* On chambers with b = π_{m+1} the chain is
   (w(S₁), …, w(S_m), 0, …, 0), so c^{(m)} applies.
   - For every m ≥ j: #{π : π₁ = a, S_j = S, b = π_{m+1}} = (j−1)!(4−j)!.
   - Hence the weight of S is (j−1)!(4−j)! · Σ_{m≥j} c_j^{(m)} = (6,2,2,6)·(4,−12,12,−4)
     = 24(1,−1,1,−1).
   - So Σ_π Y = Σ_{S∌b} (−1)^{|S|+1} σ(w(S)) = content(g).
3. *Trailing-zero boundary cases.*
   - Star with Σw = 0: chambers with b last now use c^{(3)}. The discrepancy is
     (Σ₁ − Σ₃)/2, which vanishes by complementation within [5]∖b.
   - Linear α with one α_e = 0: chambers with e last use c^{(3)}. The two sums cancel
     term by term.
4. *Interior zeros* (w(S) = 0 or α(S) = 0 for some 2 ≤ |S| ≤ 3). Both sides of (★) are linear
   on each face of the resonance arrangement {w(S) = 0 : S ⊆ [4]}.
   - `code/verify_L.py` checks (★) exactly on all 1701 faces (370 regions, 117 flats), for stars
     and for linear neurons. Each face has an exact rational witness, and the face list is
     certified complete by Zaslavsky's formula on every flat.
   - Output `PASS`, 35 s. It is now part of CI.

**The coefficients are forced.**
- The linear identities allow c_j^{(4)}(j−1)!(5−j)! = (24+u, −24−t, 24+t, −24−u). (The two
  complement relations Σ₁ = Σ₄ and Σ₂ = Σ₃ are the only freedom.)
- Vanishing on non-mixed chains: 3(24+u) = 2(24+t).
- The star identity at |S| = 4: c₄^{(4)} = −4.
- Hence u = 0, t = 12, and c^{(4)} = (1, −6, 9, −4). Then c^{(3)}, c^{(2)} follow up to a
  parameter x, which degenerate linear neurons force to 0.
- A least-squares fit over all sign patterns found the same values: unique on generic patterns,
  3 free parameters on interior-zero patterns.

**What the certificate means.** It is Euler's formula for additive functions plus
complementation, normalised so that non-mixed chains get weight 0.
- Stars and linear forms are exactly the quadratic neurons that are additive on a down-closed
  family (the sets avoiding b) and zero elsewhere.
- (★) fails for every other natural family tested: co-stars Σ w_c(x_b − x_c)₊ (56% of random
  instances), star + linear (87%), star + star with different centres (79%), random quadratics
  (91%).
- This matches the d = 5 identity, whose two non-cheap neurons are sums of two tripod stars.
- So the cheap class of §9 cannot be enlarged with this certificate. Co-stars are harmless for
  (C) anyway: a co-star lies in N(U,ρ) only if all its leaves lie in U.

**Side facts found on the way** (scratch fullsupp.py, minsys.py).
- In the R = 2 dictionary, the only full-support neurons in closed systems are stars with Σw = 0.
  The minimal such system is the antisymmetrisation Σ_{τ∈S₅} sgn(τ) σ(G∘τ) of a single star
  with weights (2,1,−1,−2). Any antisymmetric braid-linear function has f ≡ 0, so its content
  is trivially 0.
- The gadgets Γ_α of §9 have nonzero content individually. The certificate shows how their
  contents cancel: chamber by chamber, through (II), with no global pairing argument.

**Status.** In the braid model:
- (L) is proved: hand proof for generic weights, exact finite check for the degenerate faces;
- Ω(d²) ⟸ (C);
- (C) is proved for star-supported neurons. The general case is the remaining gap.

## 11. Progress on (C) (2026-12-25, later)

**Setting.** Fix U and realise ρ by i.i.d. uniform labels λ_v on W. Element c is inserted
validly iff β_c + q(c, R_c) = 0, where R_c = {v ∈ W : λ_v < λ_c}. Only the W-neighbours of c
matter, and crossing a neighbour's label changes the left side by q ≠ 0.

**Lemma 1\* (conditional product bound; proved).** Take any X ⊆ W and fix λ_X. Let I ⊆ W∖X be
a set of vertices, each with a neighbour in W∖X, pairwise at distance ≥ 3 in Γ[W∖X]. Then

  P(V | U, λ_X) ≤ Π_{c∈I} (1 − 1/(4 deg_W c)).

*Proof.*
- As λ_c varies, c's condition is constant on the cells cut out by the labels of its
  W-neighbours. These labels are random for neighbours outside X and fixed for those in X.
- The two cells adjacent to the label of a random neighbour v cannot both be valid.
- Given the other cut points J₁, …, J_{k+1}, the label λ_v is uniform, so the missing mass is
  at least E[distance to the nearest cut point] = Σ|J_i|²/4 ≥ 1/(4 deg_W c).
- The label sets {c} ∪ N_{W∖X}(c) are disjoint for c ∈ I, so the events are independent.
  (A Monte-Carlo check shows the constant is tight.) ∎

The unconditional Lemma 1 of §9 gets 2/3 per vertex, from exchangeability of the gaps.

**Lemma H (hub cost without logarithm; proved).** Take h ∈ W, any X ⊆ W∖h with λ_X fixed, and
L ⊆ N_W(h)∖X such that the sets {c} ∪ (N_W(c)∖(X∪{h})), c ∈ L, are pairwise disjoint. Then
P(V | U, λ_X) ≤ 2/|L|.

*Proof.*
1. Each c ∈ L requires h absent (r_c = A) or present (r_c = P), never both, since q_ch ≠ 0.
   The requirement is a function of λ_c and the labels of its own outer neighbourhood.
2. Given λ_h = t, the events are independent. So P(V | λ_h = t) ≤ Π(1 − x_c(t)), with
   x_c(t) = P(λ_c < t, r_c ≠ A) + P(λ_c > t, r_c ≠ P).
3. For t < t′, every λ_c ∈ (t, t′) is counted in x_c(t) or in x_c(t′). So, with X(t) = Σ_c x_c(t),
   X(t) + X(t′) ≥ |L| · |t − t′|.
4. Hence the set {X ≤ K} has measure ≤ 2K/|L|, and ∫₀¹ e^{−X} = ∫₀^∞ e^{−K} |{X ≤ K}| dK ≤ 2/|L|. ∎

This recovers Lemma 2 of §9 (1/(D+1)) up to a factor 2. It does not need an induced star, and
other hubs can be absorbed into X.

**Prop. C1 (bounded degree; proved).** If max deg Γ ≤ Δ, then P(V∩Q) ≤ C(1+Δ)⁴/d².

*Proof.*
1. V∩Q forces q|_U ≠ 0, otherwise g|_U is reduced linear. Let M be the set of non-isolated
   vertices and m = |M|. Then |U∩M| ≥ 2, which has probability ≤ 10m²/(d(d−1)).
2. Given U, Γ_W has ≥ m − 5 − 5Δ non-isolated vertices. A greedy distance-3 choice gives
   |I| ≥ (m − 5 − 5Δ)/(1 + Δ²), and Lemma 1 gives P(V | U) ≤ (2/3)^{|I|}.
3. Maximise m² (2/3)^{(m−5−5Δ)/(1+Δ²)} over m. ∎

**Prop. C2 (all high-degree vertices in U; proved).** Let H = {deg > Δ}. Then
P(V ∩ Q ∩ {H ⊆ U}) ≤ C(1+Δ)⁴/d².

*Proof.*
- |H| ≥ 2: the bound is 20/d².
- |H| = 0: this is C1.
- |H| = 1, H = {b}. Put δ_c = α_c + q_bc. Let M′ be the non-isolated vertices of Γ − b, and
  E = {c ∉ M′ ∪ b : δ_c ≠ 0}.
  - V forces E ⊆ U, because such c has no W-neighbour and its condition reads δ_c = 0.
  - If U∖b misses E ∪ M′, then g|_U = (1 − s_b)ψ + α_b s_b, and g(U) = 0 forces α_b = 0, so
    g|_U is a star.
  - So Q forces U∖b to meet E or M′. The first case costs ≤ 20/d². The second costs
    ≤ (5/d)(4m′/d)(2/3)^{(m′−4−4Δ)/(1+Δ²)}, by Lemma 1 on Γ′_W. ∎

**Prop. C3 (one hub plus bounded degree; proved).** Suppose Γ = star(b) ∪ Γ′, where Γ′ has
max degree ≤ Δ and b has arbitrary degree. Then P(V∩Q) ≤ C(1+Δ)⁶/d².

*Proof.*
- b ∈ U: this is C2 with threshold Δ + 1.
- b ∈ W: Q needs a Γ′-edge inside U, so |U∩M′| ≥ 2. Condition on λ_b (X = {b}). Lemma 1\*
  charges each vertex of a distance-3 set of Γ′_W at least 1/(4(Δ+1)), and
  |I| ≥ (m′ − 5 − 5Δ)/(1+Δ²).
- So P ≤ 10m′²/d² · exp(−(m′ − 5 − 5Δ)/(4(Δ+1)(1+Δ²))) ≤ C(1+Δ)⁶/d². ∎

With §9: braid-model networks whose mixed second-layer neurons all have this shape (one hub plus
a Δ-sparse remainder, which includes stars and linear forms) need w₂ ≥ c d²/(1+Δ)⁶.

**Relocation lemma (proved; no structure of g needed).** Write the flag as a permutation τ, with
U = {τ₁, …, τ₅} and P_s = {τ₁, …, τ_s}, and put μ_x(s) = α_x + q(x, P_s∖x).
- Take x at position p and p′ > p. Moving x to position p′ gives a valid flag iff μ_x vanishes
  on (max(p,5), p′]. (The new prefix sets are P_{s}∖x, and g(P_s∖x) = −μ_x(s).)
- If μ_x(p′) ≠ 0, the moved flag's last failure is at level p′ − 1. This identifies x and p′
  from the moved flag alone.

**Double switching (proved).** Call x ∈ U *loud* if N_x = #{s ∈ [6,d] : μ_x(s) ≠ 0} ≥ cd. Then

  P(V ∩ {U has two loud elements}) ≤ 20/(c²d² − cd).

*Proof.*
1. Move the two loudest elements x, y ∈ U to positions where their μ is nonzero. This gives
   ≥ c²d² − cd target flags.
2. From a target flag, the last failure identifies the later of the two moved elements. Undo
   that move; the last failure of the result identifies the other one.
3. The only ambiguity is which two elements of the new U were ρ₁ and ρ₂, at most 20 choices. ∎

**What remains for (C).**
1. *Dense high-degree cores in W.* Lemma H needs ≫ Δ² low-degree private neighbours, and
   Lemma 1\* loses when a vertex has many fixed (hub) neighbours. One needs either a multi-scale
   choice of Δ or a separate bound for dense cores, which are very constrained but not yet
   handled.
2. *Non-cheap valid flags with at most one loud element in U.* The second special element is
   then quiet because early W-elements compensate it.
   - Example: a star at b ∈ U, a defect e ∈ U and y ∈ W with δ_e = −q_ey and δ_y = −q_ye. Here
     μ_e = 0 exactly after y arrives, and P(V∩Q) ≈ P(b, e ∈ U) is still ≈ 20/d².
   - Moving y later is a valid relocation that makes e loud. This is a transport argument from
     few-loud to two-loud flags. The general version needs a description of quiet elements.
3. Losses of polylog d, or even d^ε, would already give a superlinear braid-model bound.

**Status (braid model).**
- (L) is proved (§10).
- (C) is proved for bounded degree, for all high-degree vertices in U, and for one hub plus
  bounded degree.
- The general (C) is open, and it is the only remaining step to w₂ = Ω(d²) in the braid model.

## 12. A top-down view of (C), and a reduction to reflected neurons (2026-12-25, later)

**Notation.** Write the flag as a permutation τ with P_s = {τ₁, …, τ_s}, U = P₅ and n = d. V means
g(P_s) = 0 for 5 ≤ s ≤ n. For a set P with g(P) = 0, its *blocked set* is

  B(P) = {z ∈ P : g(P∖z) ≠ 0} = {z ∈ P : μ_z(P) ≠ 0},  where μ_z(P) = α_z + q(z, P∖z),

and b(P) = |B(P)|. A blocked element cannot be the next one removed when the flag is read from the
top down.

**Prop. T (top-down chain rule; exact).** For every event E determined by P₅,

  P(V ∩ E) = E_tilt[ Π_{s=6}^{n} (1 − b(P_s)/s) · 1_E ].

The *tilted chain* starts at P_n = [n]. At level s it removes a uniform element of P_s∖B(P_s),
and stops with weight 0 if there is none.

*Proof.* Read τ from the top. Given τ_n, …, τ_{s+1}, the element τ_s is uniform in P_s. V ∩ E holds
iff τ_s ∉ B(P_s) at every level and E holds. ∎

**Cor. T2 (deficit bound).** Call a level s ∈ [6, n] *bad* if b(P_s) ≤ 1. Then

  P(V ∩ {Σ_{bad s} 1/s ≤ h}) ≤ 20 e^{3h}/(n(n−1)).

*Proof.* On this event the product is at most Π_{good s}(1 − 2/s), which equals
20/(n(n−1)) · Π_{bad s} s/(s−2). For s ≥ 6, s/(s−2) ≤ e^{3/s}. ∎
- Double switching (§11) is the special case where two elements of U are loud at most levels.
- T2 counts blocked elements anywhere in P_s, W included. Example: a K_{2,m}-type neuron with
  g = (s_{z₁} − s_{z₂})ψ.
  - On flags with z₁ ∈ U and z₂ ∉ U, V forces z₂ = τ₆, and U is generically non-cheap. Only z₁ is
    loud in U; the leaves in U are silent from level 6 on.
  - Still z₂ (like z₁) is blocked at every level ≥ 7 where the partial sum of ψ is nonzero. So
    b ≥ 2 outside a set of levels of bounded harmonic measure, and T2 gives O(1/n²).
- T2 alone does not give (C). The quiet-defect example of §11 has bad levels above the position
  of its compensator. The reduction below is what handles such cases.

**Lemma R (bad levels are reflected; proved).** Let g(P) = 0 and S ⊆ P.
- b(P) = 0 iff g|_P(S) = q(P∖S) for all S ⊆ P.
- B(P) = {y} iff g|_P(S) = q(P∖S) + c·[y ∉ S] for all S ⊆ P, where c = g(P∖y) ≠ 0.

*Proof.* For a ∉ B(P), α_a = −q(a, P∖a). Write α_y = −q(y, P∖y) + m_y, with m_y = −g(P∖y). Using
Σ_{a∈S} q(a, P∖a) = 2q(S) + q(S, P∖S), we get g(S) = q(P∖S) − q(P) + m_y[y ∈ S]. Then g(P) = 0
gives q(P) = m_y. ∎

So at a bad level the neuron is the *reflection* S ↦ P∖S of a pure quadratic, with at most one
linear term. Call a reduced neuron on E *reflected* if b(E) ≤ 1.

**Lemma (consecutive bad levels; proved).** Suppose P and P∖z are both bad, with B(P) ⊆ {y} and
B(P∖z) ⊆ {y′}. Then the neighbours of z inside P lie in {y, y′}.

*Proof.* For w ∈ P∖{z, y, y′}, μ_w(P) = μ_w(P∖z) = 0, so q_wz = 0. ∎

So along a run of bad levels the removed elements are silent, leaves of the current "token" y, or
pass the token on.

**Theorem R (reduction of (C) to reflected neurons; proved).** Put F(g) = P(V ∩ Q) and

  C_R = sup { m(m−1) F(h) : m ≥ 6, h a reflected reduced quadratic on m elements }.

Then every reduced quadratic g on [n] has F(g) ≤ max(C_R, 20)/(n(n−1)). So (C) holds for all neurons
iff it holds for reflected ones.

*Proof.* Let T be the first bad level met going down from n (T = n if g itself is reflected).
1. On {T = m}, condition on τ_n, …, τ_{m+1}. The order of P_m is then uniform, and g|_{P_m} is a
   reflected reduced quadratic. So the rest of the event has probability F(g|_{P_m}) ≤
   C_R/(m(m−1)).
2. By Prop. T, the levels above m contribute at most Π_{s=m+1}^n (1 − 2/s) = m(m−1)/(n(n−1)), times
   P_tilt(T = m).
3. These events are disjoint for different m. If there is no bad level, Prop. T gives
   ≤ 20/(n(n−1)). ∎

The proof uses Q only through P₅, so the same reduction holds for any variant of the cheap class.

**Reflected neurons: structure (proved).** Let g(S) = q(E∖S) + c[y ∉ S] and h(T) = g(E∖T) =
q(T) + c[y ∈ T]. Fix U and put W = E∖U.
1. *V depends only on Γ[W].* V ⟺ h(T) = 0 for every set T of the last few elements. Read in
   reverse, the order of W must insert each z with q(z, earlier) = −c[z = y]. In the language of
   §9–11, every β_z vanishes except possibly β_y: no linear terms survive in W.
2. *Factorisation.* P(V | U) = φ(Γ[W]) := P(a uniform order of W is valid for h). The conditions
   are local to components, so φ(Γ[W]) = Π_K φ(K) over the components K of Γ − U.
3. *Q.* The co-singletons of g|_U are g(U∖x) = κ_x := q(x, W) + c[x = y]: the net weight from x
   into W. g|_U is a star at b iff q|_U ⊆ star(b) and κ_x = 0 for all x ∈ U∖b. So
   reflected-(C) reads

     E_U[ 1_Q(U) · Π_{K comp. of Γ−U} φ(K) ] ≤ C/n².

4. *Small values.*

   | component K | φ(K) |
   |---|---|
   | isolated vertex | 1 (for y with c ≠ 0: 0) |
   | single edge | 0 |
   | star with D leaves | 1/(D+1) if its centre is balanced, else 0 |
   | cherry (path on 3 vertices) | 1/3 |
   | balanced 4-cycle | 1/3 |
   | any component with an edge | ≤ 2/3 (Lemma 1) |

5. The quiet-defect example of §11 is reflected at the top level, with token b. Rename its
   compensator y to f, so that it does not clash with the token. So: a star at b ∈ U, a defect
   e ∈ U and a compensator f ∈ W. Every co-singleton of E except possibly E∖b vanishes. In the
   formula:
   - Γ − U has only isolated vertices, so φ = 1.
   - κ_e = q_{ef} ≠ 0, so g|_U is not a star.
   - Hence P(V ∩ Q) ≈ P(b, e ∈ U) ≈ 20/n² at once. Compensation by W-elements is automatic here,
     and it costs nothing.
- Checked exactly (scratch `typeR_check.py`): for 12 random reflected neurons on 8 elements and all
  56 sets U, P(V|U) = Π_K φ(K) and g(U∖x) = κ_x.

**Tools for φ (proved).** These hold for every neuron: a condition at c ∈ W depends on λ_c and on
the labels of N_W(c), and crossing a neighbour's label changes it by q ≠ 0.
- *Lemma G′ (several hubs).* Take Z ⊆ W. Let P_z be the set of private neighbours of z: those
  c ∈ N_W(z)∖Z whose only Z-neighbour is z. Then

    P(V | U) ≤ Π_{z∈Z} H_{p_z+1}/(p_z+1),  where p_z = |P_z| and H_m is the harmonic number.

  *Proof.*
  1. Fix all labels outside Z. Each c ∈ P_z then allows only one side of λ_c for λ_z.
  2. So the allowed λ_z lie in one gap of {λ_c : c ∈ P_z}.
  3. The λ_z are independent, and the sets P_z are disjoint, so the expected product of the
     largest gaps factorises.
  4. The expected largest spacing of p uniform points is H_{p+1}/(p+1). ∎

  Labels of a set X disjoint from Z ∪ ⋃P_z may also be fixed.
- *Lemma S (shared neighbourhood).* Let c₁, …, c_M ∈ W be pairwise non-adjacent, with
  N_W(c_i) = N for all i and |N| = k ≥ 1. Then

    P(V | U) ≤ A_k ⌈k/2⌉! · M^{−⌈k/2⌉}.

  *Proof.*
  1. Fix all other labels. Each c_i must fall in a window cut out by λ_N, and adjacent windows are
     never both valid.
  2. So each c_i fails with probability at least m(λ_N), the minimum weight of a vertex cover of
     the path of k+1 windows. The c_i are independent given λ_N, so P ≤ E(1 − m)^M ≤ E e^{−Mm}.
  3. A minimal cover uses at least ⌈k/2⌉ windows. A sum of j spacings is Beta(j, k+1−j), so
     P(m < t) ≤ A_k t^{⌈k/2⌉}. ∎

  This settles complete-bipartite cores K_{k,M} in W, which Lemma G′ cannot see. For example,
  the cost is ~1/M for k = 1, 2, matching the exact value for K_{2,M}.

  The general form: for pairwise non-adjacent c_i with N_W(c_i) ⊆ X,
  P(V | λ_X) ≤ exp(−Σ_i m_i(λ_X)).
- *Conjecture Φ.* For every connected weighted graph K with an edge, and all β = 0,
  φ(K) ≤ 2/e(K). (Since e(K) ≥ |K| − 1, this gives φ(K) ≤ 2/(|K| − 1).)
  - Exact values: stars have e·φ < 1; the balanced 4-cycle has 4/3.
  - K_{2,m} with balanced weights has e·φ = 1.33, 1.42, 1.37, 1.30 for m = 2, 4, 6, 8.
  - Random sampling of connected graphs on ≤ 9 vertices, biased towards balanced vertices
    (scratch `phi.py`, `phi3.py`), found nothing above 4/3. Random search is weak here, so this
    is evidence only.
  - Peeling the last vertex gives φ(K) = (1/|K|) Σ_{v balanced} φ(K − v). The induction closes
    when K has an unbalanced vertex and K − v stays connected. It needs two steps when K is fully
    balanced, and it loses at cut vertices.

**What remains for (C).** By Theorem R, only reflected neurons matter, and for them the problem
is the inequality in item 3: witnesses in U against φ of the rest.
- The quiet-defect regime of §11 becomes a counting question. Defects in U are exactly the x with
  κ_x ≠ 0, and they cost nothing in V. So one needs that many potential defects force a costly
  Γ − U.
- Dense cores reappear only through φ. Lemma S covers shared neighbourhoods; general dense cores
  need E exp(−Σ m_i(λ_X)) to be small.
- A plausible route:
  1. Prove Conjecture Φ in the edge form.
  2. Recurse on dominant hubs: a hub in U costs 5/n, and a hub in W costs φ ≤ C/deg. When there
     is no dominant hub, φ(Γ − U) ≤ C/e(Γ − U) pays for the ≤ 20e/n² chance of an edge in U.

**Status (braid model).**
- (L) is proved (§10).
- (C) is proved for bounded degree, all hubs in U, and one hub plus bounded degree (§11).
- (C) now reduces exactly to reflected neurons (Theorem R). For those, flag validity depends only
  on the weighted graph Γ − U and factorises over its components.

## 13. Reflected (C) reduces to one inequality about random orders (2026-12-25, later)

**Setting.**
- K is a graph with nonzero real edge weights q, and β : V(K) → ℝ. Write N(v) for the
  neighbourhood of v.
- An order of V(K) is *valid* if every v has β_v + q(v, Pred(v)) = 0, where Pred(v) is the set of
  neighbours of v that come before v.
- φ_β(K) is the probability that a uniform order is valid.
- Put δ_v = β_v + q(v, N(v)). Vertex v is *balanced* if δ_v = 0; only a balanced vertex can come
  last. Write u(K) for the number of unbalanced vertices and w(K) for #{v : β_v ≠ 0}.
- For a reflected neuron, P(V | U) = Π_K φ(K) over the components K of Γ − U, with β ≡ 0 except
  β_y = c (§12, items 1–2).

**Conjecture Φ′ (now proved with C₀ = 3: Theorem Ψ′, §15).** There is C₀ with φ_β(K) ≤ C₀/e(K) for every connected K with an edge and every
β that vanishes off a single vertex.

**Theorem H2 (two-level hub argument; proved).** If Φ′ holds, then every reflected neuron on
n ≥ 6 elements has F(g) = P(V ∩ Q) ≤ C/(n(n−1)). With Theorem R and the conditional theorem of
§9, braid-model networks then need w₂ ≥ c d².

*Proof.*
1. *Product form.* By Lemma 1 of §9, φ(K) ≤ 2/3 for every component with an edge. So Φ′ gives
   φ(Γ − U) ≤ (4/3)C₀/e(Γ − U) =: C₁/e(Γ − U) whenever Γ − U has an edge (max_r r(2/3)^{r−1} = 4/3).
2. *Q needs an edge in U.* If q|_U = 0, then g|_U is linear (§12, item 3). So
   P(Q) ≤ 20e/(n(n−1)), where e = e(Γ).
3. *Hubs.* Let H = {v : deg v ≥ e/10}. Then |H| ≤ 20.
   - |U ∩ H| ≥ 2: probability at most C(20,2)·20/(n(n−1)).
   - U ∩ H = ∅: e(Γ − U) ≥ e − 5e/10 = e/2. The contribution is at most
     (20e/(n(n−1)))·(2C₁/e) = 40C₁/(n(n−1)).
4. *One hub in U.* Let h ∈ U ∩ H. Put Γ′ = Γ − h, e′ = e(Γ′), M′ = the non-isolated vertices of
   Γ′, m′ = |M′|, and H′ = {v : deg_{Γ′} v ≥ e′/10} (H′ = ∅ if e′ = 0).
   - If U∖h avoids M′ ∪ {y}, every x ∈ U∖h has N(x) ⊆ {h} and κ_x = 0. Then g|_U is a star at h
     or linear, so Q fails. Hence Q forces U∖h to meet M′ ∪ {y}.
   - U∖h meets H′: probability at most 20·20/(n(n−1)).
   - Otherwise e(Γ − U) ≥ e′ − 4e′/10 ≥ e′/2 ≥ m′/4. Also P(h ∈ U, U∖h meets M′ ∪ {y}) ≤
     20(m′+1)/(n(n−1)). Together with φ ≤ 4C₁/m′ this gives ≤ 160C₁/(n(n−1)). (If m′ = 0, only
     y remains, at cost ≤ 20/(n(n−1)).)
   - Sum over the ≤ 20 choices of h. ∎

*Weaker inputs still give superlinear bounds.* The same proof shows:
- φ ≤ C₀L(e)/e with L increasing gives F ≤ C L(n²)/n², hence w₂ ≥ c d²/L(d²).
- φ ≤ C₀ e^{−θ} with θ > 1/2 gives F ≤ C n^{−2θ}, hence w₂ ≥ c d^{2θ}.
  - The hub-free case costs 20e·C₁e^{−θ}/n² ≤ C n^{−2θ}.
  - The hub case costs C(m′+1)m′^{−θ}/n² ≤ C n^{−1−θ}.

So, given Theorem R and (L), the braid-model Ω(d²) is now equivalent in strength to one
anti-concentration statement about random orders of weighted graphs. That statement no longer
involves neurons, flags or the cheap class.

**Tools for φ (all proved; any β).**
- *Window lemma.* Fix the labels of all vertices other than v. The set of λ_v that make the order
  valid is empty, or exactly one gap of {λ_c : c ∈ N(v)}.
  - Inside a gap nothing changes: v's Pred is the same, and v enters or leaves no neighbour's Pred.
  - Crossing a neighbour c toggles v ∈ Pred(c), which changes q(c, Pred(c)) by q_cv ≠ 0.
- *Orientation form.* Validity depends only on the acyclic orientation the order induces. So
  φ = Σ_{valid O} e(O)/k!, where e(O) counts linear extensions. Reversing any single edge of a
  valid orientation makes it invalid.
- *Reversal symmetry.* Reversing the order shows φ_β = φ_{β̃}, with β̃ = −δ. This swaps u and w.
- *Two recursions.* Write β^{(v)} = β + q(·, v) on N(v).
  - Backward: φ_β(K) = (1/k) Σ_{δ_v=0} φ_β(K − v). It keeps β and changes balance.
  - Forward: φ_β(K) = (1/k) Σ_{β_v=0} φ_{β^{(v)}}(K − v). It keeps every δ, so it keeps every
    balance status. This is why general β is the natural class.
- *Lemma H, unconditional form.* For every vertex h and every independent L ⊆ N(h), φ ≤ 2/|L|.
  Take X = V ∖ (L ∪ {h}) in Lemma H of §11. So φ ≤ 2/α(K[N(h)]).
- *Multi-hub form H\*.* Take distinct hubs h_i and disjoint sets L_i ⊆ N(h_i), with ⋃L_i
  independent and no c ∈ L_i adjacent to h_j for j ≠ i. Then φ ≤ Π_i 2/|L_i|. The proof is
  Lemma H applied hub by hub, after fixing all other labels.
- *Lemma F (forest).*
  - Setup: L is independent, and each c ∈ L has N(c) ⊆ X with |N(c)| ∈ {1, 2}. Build a multigraph
    on X ∪ {∂}: each c with two neighbours u, v gives an edge uv, and each c with one neighbour u
    gives an edge u∂.
  - Claim: for every forest F in the underlying simple graph, φ ≤ Π_{e∈F} 2/(m_e + 1), where m_e
    is the multiplicity of e.
  - Proof: given λ_u and λ_v, a leaf on uv is valid on at most max(D, 1 − D) of [0,1], where
    D = |λ_u − λ_v|. And min(D, 1 − D) is the circular distance from λ_u to λ_v, which is uniform
    on [0, ½] whatever λ_u is. Integrating F from its leaves gives at most
    2∫₀^{½}(1−t)^m dt ≤ 2/(m+1) per edge.
  - The extra-neighbour-free hypothesis is needed.
  - Checked by Monte Carlo (scratch `forest_check.py`).
- *Exact K_{2,M}.* The hub weights are ±1 balanced and each leaf has weights (1, −1).
  - The hubs must be adjacent in the order, and the leaves before them must have zero net weight,
    so φ = (2/(M+2))·(1/(M+1))·Σ_j z_j, where z_j is the probability that a random j-subset is
    balanced.
  - Hence φ(K_{2,M}) ~ √(2π)·M^{−3/2}. Numerically, M^{3/2}φ = 1.42, 2.13, 2.31, 2.40, 2.45, 2.48
    for M = 4, …, 256 (scratch `k2m_exact.py`).

**Conjecture Φ⁺ (sharp form).** For every weighted graph K and every β,

  φ_β(K) ≤ Π_{components C} 2/(e(C) + u(C) + 2).

By reversal, the same bound holds with w in place of u.
- Equality holds for a star with balanced centre (1/(D+1)), the cherry (1/3), the balanced 4-cycle
  (1/3), a single edge with one balanced end (1/2), and an isolated balanced vertex.
- Φ⁺ implies Φ′ with C₀ = 2, hence (via Theorem H2) the braid-model Ω(d²).
- Evidence: exact subset DP on about 2100 graphs with k ≤ 11, checking every connected induced
  subgraph (scratch `phiplus_test.py`).
  - The graphs: random graphs; balance-rich graphs whose weights are sums of alternating closed
    walks; and windmills.
  - Three β-modes: β ≡ 0, one exceptional vertex, and general β.
  - The maximum of φ·(e+u+2)/2 was exactly 1.

**Why one-step peeling does not prove Φ⁺ (proved by examples).**
- Induction on the backward recursion would need LI:
  Σ_{v balanced} ψ(K − v) ≤ |K|·ψ(K), where ψ is the right side of Φ⁺.
- Since Π 2/(x_i + 2) ≤ 2/(Σx_i + 2), LI follows from its merged form SI (one fraction for K − v).
  For a fully balanced K, SI holds with equality.
- LI holds on almost all tested graphs, but not on all.
  - *2-connected windmill* (β ≡ 0):
    - Structure: a hub w, F fixers v_i with q_{wv_i} = 1, paired by edges of weight −1, and a
      compensator z, a, b with q_{wz} = −(F−1)/2, q_{wa} = q_{wb} = −(F−1)/4 and
      q_{za} = q_{zb} = (F−1)/4.
    - Here u = 1, and every v_i fixes w.
    - The LI ratio is 1.004, 1.006, 1.008, 1.008, 1.007 for F = 8, 10, 16, 20, 30
      (scratch `gadget2.py`), while φ = 0.
  - *Exceptional hub*: a windmill whose hub is y, with β_y = 1 − F. The LI ratio is 1.029 at F = 4,
    and φ = 0 again.
- No potential of the form A/(e + c·u + B) satisfies LI for all graphs. (With exponent θ ≤ 3/4
  instead of 1 it does; see §14.) In the windmill family,
  each of the F fixers lowers e + cu by exactly 2, for every c. The other terms are O(1/F²), so to
  leading order the fixers cost 8/(9F) against a budget of u/(e+…) ≈ 6/(9F).
- SI alone is weaker still. It fails for the windmill with a pendant triangle as compensator
  (ratio 1.005 at F = 12), where LI still holds thanks to the split of K − z (scratch `gadget.py`).
- So Φ⁺ needs a non-local argument. Candidates:
  1. Multi-step or two-sided peeling.
  2. The deterministic path version: for every valid peeling, Π_j b_j/j ≤ C·ψ(K). This held with
     C < 3 in tests; a credit argument along the path might prove it.
  3. A stability statement: φ ≳ 1/e only for near-stars. Lemma H and H\* handle hubs, and Lemma 1
     handles spread-out graphs. Dense cores with shared neighbourhoods (as in K_{t,M}) are the
     remaining obstacle.

**Status (braid model).**
- (L) is proved (§10).
- (C) ⟸ reflected (C) (Theorem R, §12) ⟸ Φ′ (Theorem H2).
- So w₂ = Ω(d²) in the braid model follows from Φ′, and even φ ≤ C e^{−θ} with θ > 1/2 would give
  w₂ = Ω(d^{2θ}).
- Φ′ and its sharp form Φ⁺ are open.

## 14. An unconditional superlinear bound in the braid model: w₂ = Ω(d^{3/2}) (2026-12-25, later)

The barrier of §13 only rules out exponent 1. With exponent 3/4, one-step peeling works, and a
four-line count closes the induction.

**Theorem Ψ (proved).** Let K be a weighted graph, and let β vanish off at most one vertex. Then

  φ_β(K) ≤ Π_{components C} (1 + (e(C) + u(C))/2)^{−3/4}.

In particular, φ_β(K) ≤ (1 + e(K)/2)^{−3/4} ≤ (2/e(K))^{3/4}.

*Proof.* Put θ = 3/4, x_C = e(C) + u(C), ψ(C) = (1 + x_C/2)^{−θ} and ψ(S) = Π_C ψ(C).
1. *Induction.* The backward recursion φ(S) = (1/|S|) Σ_{v balanced} φ(S − v) keeps β, so at most
   one exceptional vertex stays throughout. The base case ψ(∅) = 1 is trivial. It suffices to prove
   LI:

     Σ_{v balanced in S} ψ(S − v) ≤ |S|·ψ(S).

   - LI for S follows from LI for each component, because the sum splits over components.
   - An isolated vertex is trivial.
   - So let K be connected with k ≥ 2 vertices. Write X = e(K) + u(K), X_v = e(K−v) + u(K−v) and
     s_v = X − X_v.
2. *Merging.* Π(1 + x_i/2) ≥ 1 + Σx_i/2, so ψ(K − v) ≤ (1 + X_v/2)^{−θ}. It therefore suffices
   that Σ_{v∈B} ((2+X)/(2+X_v))^θ ≤ k = |B| + u. Bernoulli gives (1 + t)^θ ≤ 1 + θt with
   t = s_v/(2 + X_v). So it suffices that

     θ·R ≤ u,  where R = Σ_{v∈B} s_v/(2 + X_v).

3. *Bookkeeping.* Removing a balanced v makes every balanced neighbour unbalanced and leaves
   every non-neighbour unchanged. An unbalanced neighbour becomes balanced exactly when v *fixes*
   it. Hence

     s_v = Σ_{w ∈ N(v)∩U} c_vw,  with c_vw = 2 if v fixes w and c_vw = 1 otherwise,

   so R = Σ_{w∈U} R_w, where R_w = Σ_{v ∈ N(w)∩B} c_vw/(2 + X_v).
4. *Per-vertex count.* Fix w ∈ U with d = deg w and v ∈ N(w) ∩ B. The following objects of K − v
   are distinct:
   - the d − 1 edges at w;
   - w itself, which is unbalanced in K − v unless v fixes w;
   - for each x ∈ N(w)∖{v, y}: if x is unbalanced in K − v, x counts once. If x is balanced in
     K − v, then β_x = 0 and q(x, N(x)∖v) = 0 with q_xw ≠ 0, so x has an edge xz with z ∉ {v, w}.
     Such edges are shared by at most two such x.

   Hence X_v ≥ (d − 1) + [v does not fix w] + (d − 2)/2. Let F ≤ d be the number of fixers. Then

     R_w ≤ F·2/(2 + (3d−4)/2) + (d − F)·1/(2 + (3d−2)/2) ≤ (2d + 2F)/(3d) ≤ 4/3.

   So R ≤ (4/3)u, and θR ≤ u. ∎

**Corollary (reflected (C) with exponent 3/2; proved).** Every reflected neuron on m ≥ 6 elements
has F(h) ≤ C m^{−3/2}.

*Proof.* Theorem H2 with θ = 3/4. By Theorem Ψ, φ(Γ − U) ≤ (1 + e(Γ − U)/2)^{−3/4}, directly
for the product over components.
- Hub-free U: (20e/m²)·(4/e)^{3/4} ≤ C e^{1/4}/m² ≤ C m^{−3/2}.
- One hub h ∈ U: (20(m′+1)/m²)·(8/m′)^{3/4} ≤ C m′^{1/4}/m² ≤ C m^{−7/4}.
- The remaining cases cost O(1/m²). ∎

**Theorem R with powers (proved).** If every reflected neuron on m ≥ 6 elements has
F ≤ C m^{−2θ} with 0 < θ ≤ 1, then every reduced quadratic g on [n] has F(g) ≤ (C + 20) n^{−2θ}.

*Proof.* As in Theorem R. On {T = m} the levels above m are good, so they contribute at most
m(m−1)/(n(n−1)). The total is
Σ_m P_tilt(T = m)·(m(m−1)/(n(n−1)))·C m^{−2θ} + 20/(n(n−1)) ≤ (C + 20)·n^{2−2θ}/(n(n−1)).
(Up to the harmless factor n/(n−1).) ∎

**Main Theorem (braid model; proved).** There is an absolute c > 0 such that every exact
two-hidden-layer braid-model network for max_d (the first layer's hyperplanes are x_a = x_b plus
linear terms) has

  w₂ ≥ c·d^{3/2}.

*Proof.*
1. By (L) (§10) and the flag argument (§9), Σ_k P(V_{g_k} ∩ Q_{g_k}) ≥ 1, so w₂ ≥ 1/max_g F(g).
2. By the Corollary and Theorem R with powers, F(g) ≤ C d^{−3/2} for every reduced quadratic g.
   ∎

Compare: the general bound is w₂ ≥ ⌈d/2⌉ (§0 of sharper.md, Lean). In the braid model this is
the first superlinear bound.

**Sharpness of the method.** Exponent 3/4 is optimal for one-step peeling with potentials
(1 + (e+u)/B)^{−θ}.
- In the windmill families of §13, the F fixers give R/u → 4/3, and the one-step inequality
  needs θ·(4/3) ≤ 1 + O(1/F).
- Measured R/u (top level, exact; scratch `theta_big.py`): y-hub windmill 1.14, 1.23, 1.26 for
  F = 4, 8, 12; 2-connected windmill 0.90, 1.05, 1.12.
- Each step of the proof is used near equality there: the per-vertex count, Bernoulli, and the
  merging of components.
- Sanity checks (scratch `theta_test.py`): about 800 random, balance-rich and windmill graphs with
  k ≤ 11, in β ≡ 0 and one-exceptional-vertex modes, plus the gadget families, over every induced
  subgraph.
  - The maxima: per-vertex count ≤ 1.25, LI ratio 1, φ/ψ 1.
  - No violation of the 4/3 bound or of the theorem.

**What remains for d².** (Superseded: §15 proves exponent 1, with a potential that also counts
unbalanced pendant vertices.)
- Φ′ (exponent 1) would give w₂ = Ω(d²) by the same chain.
- One-step peeling cannot reach it. The windmill configurations are exactly where φ is far below
  ψ (φ = 0 there), so a two-step argument might.
- Any exponent θ ∈ (3/4, 1] gives w₂ = Ω(d^{2θ}).

## 15. Φ′ is true, and the braid model needs w₂ = Ω(d²) (2026-12-25, later)

§14 lost the exponent at one configuration. Removing a fixer leaves its triangle partner as a
pendant leaf, and the potential e + u charges that leaf only once. Charging unbalanced pendant
vertices twice fixes this, and then exponent 1 goes through with no Bernoulli loss.

Notation: ℓ(K) is the number of unbalanced vertices of degree 1, and X(K) = e(K) + u(K) + ℓ(K).
X is additive over components.

**Theorem Ψ′ (proved).** Let K be a weighted graph, and let β vanish off at most one vertex y. Then

  φ_β(K) ≤ Π_{components C} 3/(3 + e(C) + u(C) + ℓ(C)) ≤ 3/(3 + e(K)).

Equality holds for every star K_{1,D} with β ≡ 0 and balanced centre (φ = 1/(D+1)), and for a
single edge with β at one end (φ = 1/2).

*Proof.* Put ψ(S) = Π_C 3/(3 + X(C)).
1. *Induction.* This is exactly as in §14: the backward recursion keeps β, so it suffices to prove
   LI, Σ_{v balanced in K} ψ(K − v) ≤ k·ψ(K), for connected K with k ≥ 2 vertices. Write B and U
   for the balanced and unbalanced vertices, X = X(K), X_v = X(K − v), and d_w = deg w.
2. *Merging.* Π(1 + x_C/3) ≥ 1 + Σx_C/3 gives ψ(K − v) ≤ 3/(3 + X_v). Since k = |B| + u, LI
   follows from

     R := Σ_{v∈B} (X − X_v)/(3 + X_v) ≤ u.

3. *Exact bookkeeping.* Fix v ∈ B, and say v *fixes* w ∈ N(v) ∩ U if w is balanced in K − v
   (f_vw = 1).
   - Each removed edge vz is attributed to its other endpoint z. Below, "change" means X_v − X.
   - Vertices not adjacent to v keep their degree and status.
   - A balanced neighbour x becomes unbalanced, since δ_x(K−v) = −q_xv ≠ 0 whatever β is. It
     becomes unbalanced, with degree d_x − 1. Its net change in X is
     −1 + 1 + [d_x = 2].
   - An unbalanced neighbour w changes X by −1 − f_vw − [d_w = 1] + [d_w = 2, f_vw = 0].

   Hence

     X − X_v = Σ_{w ∈ N(v)∩U} c_vw − a_v,

   with c_vw = 1 + f_vw + [d_w = 1] − [d_w = 2, f_vw = 0] ≥ 0 and a_v = #{x ∈ N(v)∩B : d_x = 2}.
4. *Charging.* Each pair (v, x) counted by a_v has exactly one other neighbour w of x. Charge
   −1/(3 + X_v) to that w if w ∈ U, and keep only the charges with v ∈ N(w) (the rest only lower
   R). For w ∈ U let

     λ^w_v = #{x ∈ N(w) ∩ B : N(x) = {w, v}}  (v ∈ N_B(w) := N(w) ∩ B).

   Then R ≤ Σ_{w∈U} D_w, with D_w = Σ_{v∈N_B(w)} (c_vw − λ^w_v)/(3 + X_v). It remains to show
   D_w ≤ 1.
5. *Degree 1.* c_vw ≤ 3, so D_w ≤ 3/(3 + X_v) ≤ 1.
6. *Degree 2.* c_vw = 2f_vw. A fixer v leaves w with one neighbour v′ and β_w + q_wv′ = 0, so
   w = y. So there are at most two fixers, and non-fixers contribute −λ ≤ 0. In K − v, w keeps
   the edge wv′, so X_v ≥ 1. (In fact X_v ≥ 3, since v′ ≠ y is then an unbalanced pendant.)
   Hence D_w ≤ 2·2/4 = 1.
7. *Degree d ≥ 3.* Here c_vw = 1 + f_v. Put κ_v = 1 + f_v − λ_v and a = |N(w) ∩ U|. Call a
   *w-fan* a component of K − w that is a tree with ≥ 2 vertices, lies in N(w), and is balanced
   in K. Let τ be the number of w-fans.
   - (a) X_v ≥ 2d − 2 − f_v − τ_v. Here τ_v is the number of tree components of K − v − w lying
     inside B′_v, the set of x ∈ N(w)∖v that are balanced in K − v with deg_{K−v} x ≥ 2.
     - K − v keeps the d − 1 edges at w, and w counts 1 − f_v in u.
     - Each x ∈ N(w)∖v is either unbalanced in K − v (counted in u) or in B′_v. An x ≠ y that
       is balanced in K − v has q(x, N(x)∖v) = 0 with q_xw ≠ 0, so it has a neighbour off
       {v, w}. The only exception is y as a balanced pendant. The count below charges 1 for it
       whether or not it occurs.
     - The edges of K − v − w are disjoint from the d − 1 edges at w.
     - In K − v − w, each component C meeting B′_v has ≥ |C ∩ B′_v| edges, unless C ⊆ B′_v is
       a tree, where it has one fewer. (Every vertex of B′_v has degree ≥ 1 there.)
     - Total: X_v ≥ (d−1) + (1−f_v) + (d−2) − τ_v.
   - (b) τ_v ≤ τ + a. Take a tree component C counted by τ_v.
     - If no vertex of C is adjacent to v, then C is a component of K − w, balanced in K, so it
       is a w-fan.
     - Otherwise a vertex x ∈ C adjacent to v is balanced in K − v, hence unbalanced in K
       (q_xv ≠ 0), so C meets N(w) ∩ U.
     - This gives an injection: a C of the first kind maps to itself as a w-fan (it has ≥ 2
       vertices, since B′_v has degree ≥ 1 in K − v − w), and a C of the second kind maps to a
       vertex of C ∩ N(w) ∩ U (C ⊆ B′_v ⊆ N(w)). Distinct C are disjoint.
   - (c) Σ_v κ_v⁺ ≤ 2(d − a) − τ. Always κ_v ≤ 2. A w-fan T has a leaf x whose neighbours are w
     and its parent v ∈ T ⊆ N_B(w). Then x is balanced and N(x) = {w, v}, so λ_v ≥ 1 and
     κ_v⁺ ≤ 1. Fans are disjoint, so these v are distinct. Sum over the d − a = |N_B(w)| vertices
     v.
   - Combining, with f_v ≤ 1 and τ ≤ (d − a)/2: 3 + X_v ≥ 2d + 1 − f_v − τ − a ≥ 2d − a − τ > 0
     uniformly in v, so

       D_w ≤ Σ_v κ_v⁺/(3 + X_v) ≤ (2(d − a) − τ)/(2d − a − τ) ≤ 1. ∎

**Main Theorem (braid model; proved).** There is an absolute c > 0 such that every exact
two-hidden-layer braid-model network for max_d has w₂ ≥ c·d².

*Proof.*
1. Theorem Ψ′ is Φ′ with C₀ = 3, already in product form: φ(Γ − U) ≤ 3/(3 + e(Γ − U)). So
   Step 1 of Theorem H2 holds directly with C₁ = 3.
2. Theorem H2 then gives F(h) ≤ C/(m(m−1)) for every reflected neuron on m ≥ 6 elements.
3. Theorem R (§12) extends this to F(g) ≤ (C + 20)/(n(n−1)) for every reduced quadratic g.
4. (L) (§10) and the flag argument (§9) give Σ_k F(g_k) ≥ 1, hence w₂ ≥ d(d−1)/(C + 20). ∎

The constants in H2 are crude (C is of order 10⁴) and were not optimized.

**Remarks.**
- *Why ℓ.* With X = e + u, the windmill configurations of §13 defeat exponent 1. With ℓ, the
  pendant leaf left by removing a fixer is charged twice. Then the degree-2 case contributes
  c_vw = 2f_vw instead of 1 + f_vw, and §14's per-vertex constant 4/3 drops to 1.
- *Charging ℓ three times fails.* Replacing ℓ by 2ℓ gives LI ratio 1.27 (scratch `ell_test.py`,
  B = 3, λ = 2). B = 3 is forced by the star.
- *Compared with Φ⁺.* Φ⁺ (2/(e+u+2), §13) remains open. It would improve constants only.
- *Sanity checks (computation is confirmation only).*
  - Every induced subgraph of about 600 random, balance-rich and windmill graphs with k ≤ 10,
    in both β-modes, plus the gadget families (scratch `ell_test.py`, `ell_perw.py`,
    `perw_steps.py`): φ ≤ ψ, LI, the identity of Step 3, (a), (b), (c) and D_w ≤ 1.
  - An exact rational check of R ≤ u at the top level on 3015 graphs with k ≤ 18, including
    windmills and gadgets up to F = 14 (scratch `ell_exact_big.py`).
  - No violations. Equality occurs (stars).
- *Scope.* This is the braid model of §7: first-layer hyperplanes x_a = x_b plus linear terms.
  - For general first layers the bound is still w₂ ≥ ⌈d/2⌉ (Lean, sharper.md).
  - Known constructions are exponential (README), so whether d² is the truth in the braid model
    is open.

**Chain of dependencies for the Main Theorem.**
- §7: the braid dictionary and exactness (I)+(II).
- §9: flags, Σ_k P(V_k ∩ Q_k) ≥ 1 given (L).
- §10: (L), with `code/verify_L.py` covering the degenerate faces.
- §12: Lemma R and Theorem R.
- §13: Theorem H2.
- §15: Theorem Ψ′.

Every link is marked proved.

**Independent check of Theorem Ψ′ (2026-12-25).** A separate referee pass checked §15 line by line
and found no gap. The clarifications above came from it. It also checked everything exactly by
computer: φ ≤ ψ, the identity of Step 3, R ≤ u, D_w ≤ 1, (a), (b) and (c).
- All connected graphs on ≤ 6 vertices with weights in {±1, ±2} and β_y ∈ {0, ±1, ±2, ±3}, y at
  every vertex: about 2·10⁹ instances.
- All connected 7-vertex graphs with weights ±1, and those with e ≤ 9 and weights in {±1, ±2}.
- About 145k adversarial instances (windmills, pendants at y, K_{a,b}, fans) and 22k hill climbs
  on D_w.

There were no violations. Every maximum equals 1, reached only at stars. Under the ℓ-potential the
windmills are far from tight (R/u = 8/15 for the y-hub windmill with F = 8). Scratch:
`referee/core.py`, `exh.c`, `exh2.c`.

The other links (§7, §9, §10, §12, §13) have not had an independent read.
*(2026-12-26: the paper version of the whole chain, paper §7, was refereed line by line. No error or
gap was found; the minor fixes are in commit c2096fb.)*

## 16. General first layers: the random-restriction method (2026-12-25, later)

The braid proof is a probabilistic method: a random restriction. Restrict the network to a
uniformly random flag point. max_d becomes max_U with |U| = 5, so some surviving neuron must carry
degree-5 content. Every neuron survives non-cheaply with probability O(1/d²). This section records
what carries over to arbitrary first layers.

**Lemma G1 (translation reduction; proved).** If max_d = Σ_{k≤w₂} c_k σ(G_k) + H with G_k, H ∈ R1h,
then there is an identity of the same form, with at most w₂ neurons, in which every first-layer
normal has zero sum and every G_k is translation invariant.

*Proof.* Take the germ at 1. Since max_d(1 + εz) = 1 + ε max_d(z), only neurons with G_k(1) = 0
survive non-affinely, with germ Ĝ_k(z) = Σ_{⟨w_i,1⟩=0} a_ki σ(⟨w_i,z⟩) + ⟨λ_k,z⟩. Also
Ĝ_k(1) = G_k(1) = 0 by homogeneity, so ⟨λ_k, 1⟩ = 0. ∎

**Lemma G2 (restriction to a face; proved).** Let F_U = {x_U constant, x_U > x_c for c ∉ U} and
L_U = span F_U. For p ∈ F_U off every first-layer hyperplane not containing L_U:

  max_U(z) ≡ Σ_{k : G_k(p)=0} c_k σ(Ĝ^p_k(z))  (mod R1h on ℝ^U),

where Ĝ^p_k(z) = Σ_{i∈I_U} a_ki σ(⟨w_i, z⟩) + ⟨λ^p_k, z⟩ and I_U = {i : supp w_i ⊆ U}.
- Only first-layer neurons with zero-sum normal supported in U survive.
- λ^p_k depends on the cell of p. In the braid model it does not depend on the order below U.
- For generic p, G_k(p) = 0 iff G_k vanishes on a neighbourhood of p in L_U.

*Proof.* As for the flag lemma (§8): the other neurons are affine near p, and max_d(p + εz) =
max_d(p) + ε max_U(z_U). ∎

**Lemma G3 (lexicographic flag points; proved).** Fix a flag (U, ρ) and p(t) = Σ_j t_j 1_{F_j}.
- On the open cone t₀ > K t₁ > K² t₂ > ⋯ > 0 with K large, every ⟨w_i, p(t)⟩ has the sign of the
  first nonzero term among w_i(F₀), w_i(F₁), …. So the cell of p(t) depends only on (U, ρ), and
  G(p(t)) = Σ_j t_j D_j(G; U, ρ), with D_j = Σ_i a_i [w_i ≻ 0] w_i(F_j).
- Vanishing at a random lexicographic flag point is the combinatorial event D_j = 0 for all j, as
  in the braid model, where D_j = g(F_j).
- The insertion condition at c = ρ_j is Σ_{i ∋ c} a_i [w_i ≻ 0] w_ic = 0. For |supp w_i| ≥ 3,
  [w_i ≻ 0] depends on which element of supp w_i ∖ U comes first. So the random-order constraints
  of §13–15 become hypergraph constraints.

**Lemma G4 (content survives at odd level; proved).** For a translation-invariant f, put
κ_n(f) = Σ_{S⊆[n]} (−1)^{n−|S|} f(1_S).
- If n is odd, κ_n vanishes on every R1h function with zero-sum normals.
- κ₅(max₅) = ±1.

*Proof.* f(1_{S^c}) = f(−1_S) by translation invariance, and for odd n the signs of S and S^c are
opposite. So κ_n(f) = ½ Σ_S (−1)^{n−|S|} (f(1_S) − f(−1_S)) depends only on the odd part of f. For
f = σ(⟨w,·⟩) the odd part is ½⟨w,·⟩, whose top coefficient vanishes. ∎
- Checked by brute force (scratch `raycontent.py`): all zero-sum w ∈ [−3,3]ⁿ for n = 3, 5, and
  [−2,2]ⁿ for n = 7, give 0. For even n many give nonzero values: 114 of 230 for n = 4.
- So the content bookkeeping of §9 at |U| = 5 is not special to the braid model. It is the parity
  functional of §1, applied after the restriction.

**Lemma G5 (the cheap first-layer pieces; proved).** For zero-sum w, σ(⟨w,x⟩) vanishes on all of
F_U iff w_c ≥ 0 for every c ∉ U, that is, iff supp w⁻ ⊆ U.

*Proof.* On F_U, ⟨w, x⟩ = Σ_{c∉U} w_c (x_c − x_U), and the x_c − x_U < 0 are free. ∎
- Call H ∈ R1h *b-dead* if H ≤ 0 wherever x_b is maximal. Examples: generalized stars,
  Σ_i a_i σ(⟨w_i,x⟩) with every supp w_i⁻ = {b}, and max(x_a, x_b) − x_c (c-dead).
- A b-dead neuron survives at every 5-face U ∋ b, a fraction 5/d. So, as in the braid model, the
  cheap class must contain the b-dead germs.

*(Correction, §19: with 𝒞 = generalized stars, (C_gen) below is false. Merged null blocks survive at
every flag point with a non-star germ. The cheap class must contain their germs, as 𝒞′ of §19 does.
§20 enlarges it again: at reverse-lex points the cheap class must be 𝒞″, and supports must be
bounded.)*

**The general template (conditional; the proof of §9 verbatim).** Let 𝒞 be a class of germs.
Suppose:
- (L_gen) max₅ ∉ span{σ(H) : H ∈ 𝒞} + R1h(ℝ⁵), where R1h has arbitrary hyperplanes. Better, the
  analogue for closed systems: their κ₅ vanishes.
- (C_gen) every translation-invariant G ∈ R1h has
  P(G(p) = 0 and Ĝ^p ∉ 𝒞) ≤ C/d² over a random lexicographic flag point.

Then every network for max_d has w₂ ≥ d²/C.

**What does not carry over.**
1. (L) of §10 used the braid structure: stars centred elsewhere do not depend on x_β on R_β.
   For generalized stars this fails, because a normal with w_β > 0 sees x_β. The b-dead class is
   much larger than braid stars. Whether it can carry degree-5 content is the first open question.
   If it can, 5-faces alone cannot beat linear for general networks.
2. Theorem R and H2 used that g is quadratic, so that the bad levels are reflections of a graph.
   Lemma G3 replaces graphs by hypergraphs, with constraints of the form "c is the first element
   of supp w_i ∖ U".
3. Theorem Ψ′ is pairwise. Its proof is a one-step potential argument, and a hypergraph version is
   plausible but not attempted.

**Order of work.** First decide (L_gen) for 𝒞 = b-dead germs, a statement in dimension 4. Then
attempt (C_gen), starting from the bounded-support model: every first-layer normal has support at
most s, so that the hypergraph constraints have bounded rank.

### 16.1 (L_gen): what is now known (2026-12-25, later)

**Reductions (proved).**
1. *Braid stars are already handled.* Theorem L (§10) allows reduced linear neurons σ(⟨α,x⟩), and
   these span R1h with arbitrary hyperplanes. So max₅ ∉ span{σ(braid stars), σ(conforming)} +
   R1h(all hyperplanes). (L_gen) is only about stars with non-braid normals.
2. *The surviving cheap class is exactly the generalized stars.* A neuron that survives at every
   face U ∋ e must vanish on R^e, not merely be ≤ 0 there. If H ≤ 0 on R^e but H ≢ 0 near F_U,
   then H(p) < 0 and the neuron is inactive at p.
   - Claim: an R1h function vanishes on R^e iff it is a generalized star
     Σ_v a_v σ(⟨v, x − x_e1⟩) with v ≥ 0.
   - Proof: a hyperplane meeting int R^e carries no jump, so every hyperplane with nonzero jump
     has a normal of constant sign on R^e. Orient each so that its ReLU vanishes on R^e. The
     remaining linear term vanishes on the full-dimensional cone R^e, so it is 0. ∎
   - *(See §19.)* This concerns neurons that survive at the faces U ∋ e because they vanish on
     R^e. Theorem M of §19 gives neurons that survive at every face, at flag points, with germs
     that are not generalized stars.
3. *Ray values do not see the difference.* For x = 1_S, ⟨v, 1_S − [e∈S]1⟩ = v(S) − [e∈S]|v|, so
   a generalized star has the same ray values as its braid shadow Σ_c w_c σ(x_c − x_e),
   w = Σ_v a_v v. Hence it has the same κ₅. They differ only inside chambers.
   - Example: σ(x₁+x₂+x₃−3x₀) is dead near the face 1_{01} (x₀ = x₁ on top), while its shadow
     Σ_c σ(x_c − x₀) is kinked there.
4. *No shortcut through level 4.* Restriction to F_{[5]∖β} maps generalized stars to generalized
   stars, so (L_gen) at level 4 would imply it at level 5. But max₄ ∈ span{σ(braid stars)} + R1h,
   by the explicit identity of §16.3. The obstruction lives at level 5, as Lemma G4's
   parity suggests.

**A compact certificate for Theorem L (found by computer; checked; hand proof pending).** For f
translation invariant, let r_k = 1_{[k]} in the chamber x₁ ≥ ⋯ ≥ x₅, and let ∂_{a→b} be the
one-sided derivative at r_a towards r_b. Put

  Λ(f) = Σ_{τ∈S₅} [ ⅛(∂_{3→1} − ∂_{3→2}) − (1/12)(∂_{4→1} − ∂_{4→3}) ] (f∘τ)
         + (1/24) Σ_{τ∈S₅} (f(τr₂) − f(τr₄)).

- On chamber-linear functions, Λ = κ₅. So Λ(max₅ − mean) = 1, and Λ kills conforming neurons
  (GHL).
- Λ vanishes on all 624 braid stars with weights in [−2,2]⁴, degenerate ones included, and on all
  624 ReLUs of zero-sum normals in that box (scratch `lgen/checkcert.py`).
- In the 16-parameter S₅-symmetric family of ray values and edge derivatives at rays, it is the
  unique solution up to scale (`lgen/cert.py`).
- In fold form, a chamber with chain vector v contributes
  T(v) = ⅛([v₃>0](v₁⁻−v₂⁻) + [v₃<0](v₁⁺−v₂⁺)) − (1/12)([v₄>0](v₁⁻−v₃⁻) + [v₄<0](v₁⁺−v₃⁺)).
  T is even, 1-homogeneous and zero on non-mixed chains, so it can replace the Y of §10, which
  needed tables at interior zeros. A hand proof of (★) for T, by Euler and counting as in §10,
  is the next step.
- Every term is a parity functional of a germ: κ₅ at the 5-face, and the germs at the 3-face
  1_{[3]} and the 4-face 1_{[4]}. So each term kills R1h separately, and stars cancel only in
  the sum.

**(L_gen) for generalized stars: open.** *(The "evidence" below is withdrawn by Theorem N, §16.2: on
any finite set of probes, generalized stars match every function, so finite span tests only speak
about their own dictionaries.)*
- *Exact span tests* (S₅ orbit sums, rank mod p on integer points; `lgen/span5.py`, `span6.py`).
  max₅ is not in span{σ(dictionary)} + R1h for:
  - all two-term generalized stars with normals in {0,1,2}⁴, all three-term ones with normals in
    {0,1}⁴, and braid stars with 3 or 4 terms (3155 orbit representatives);
  - 1213 random stars with 2 to 4 terms and normals in {0,1,2}⁴.

  These say only that these dictionaries are too small (§16.2). They are not evidence for (L_gen).
- *Local certificates fail.* Natural families of certificates cannot separate generalized stars
  from max₅:
  - ray values plus edge derivatives at rays (16 parameters);
  - all directions in {0,1,2}⁵ at the face points 1_{[k]} (216 parameters);
  - germs at all multi-level points of {0,1,2}⁵ (972 parameters).

  In each case the braid constraints leave certificates, and adding random generalized stars kills
  them all. In the last family their probe vectors span only a 250-dimensional space, which
  contains max₅'s probe vector. Scratch: `cert.py`, `cert3.py`, `cert4.py`, `cert5.py`.
- Theorem N (§16.2) explains this: no finite set of germ probes, at any level, can separate. A
  proof of (L_gen) must use global exactness. Alternatively, (L_gen) fails
  for richer stars than the dictionaries above. In that case random 5-faces cannot beat linear
  for general networks. The natural follow-up question would then be whether generalized stars
  can compute max_d globally with few second-layer neurons.

### 16.2 Generalized stars are locally dense (Theorem N; proved)

**Setting.** X = ℝ⁵/ℝ1. 𝓕 is the space of positively homogeneous CPWL functions on X, that is,
translation-invariant ones on ℝ⁵. For f ∈ 𝓕 and p, h ∈ X the one-sided derivative f′(p; h) exists.
A *germ functional* is Λ(f) = Σ_j ν_j f′(p_j; h_j), a finite sum. Point values are included, since
f(p) = f′(p; p).

**Theorem N.** If a germ functional vanishes on σ(G) for every generalized star G (every centre,
any finitely many normals v ≥ 0, any coefficients), then it vanishes on all of 𝓕. The same holds
if every normal v has support ≤ 2, that is, first-layer normals of support ≤ 3.

Equivalently, for every finite set of probes (p_j, h_j), the probe vectors of the σ(generalized
stars) span those of 𝓕. In particular, on any finite set of probes, max₅ agrees with a finite
combination of σ(generalized stars), even with no one-hidden-layer terms.

**Proof.**

*Notation.*
- Fix a centre e, write y = x − x_e1, and for a finite V ⊂ ℝ^{[5]∖e}_{≥0} put
  φ(x) = (σ(⟨v,y⟩))_{v∈V} ∈ ℝ^V_{≥0} and G_a = ⟨a, φ⟩.
- The germs are φ′(p;h)_v = ⟨v,y_h⟩, σ(⟨v,y_h⟩) or 0, according as ⟨v,y_p⟩ is >0, =0 or <0.
- σ(G_a)′(p;h) is ⟨a,φ′(p;h)⟩, 0 or σ(⟨a,φ′(p;h)⟩), according as G_a(p) is >0, <0 or =0.

*Two facts.*
- (F1) For homogeneous f: f′(p; h+tp) = f′(p;h) + t f(p) and f′(λp; h) = f′(p; h) for λ > 0.
  - So we may take the base points pairwise non-proportional and write Λ = Σ_p Λ_p with
    Λ_p(f) = Σ_k ν_pk f′(p; h_pk).
  - Let ν̄_p be the image of ν_p in T_p = X/ℝp. If ν̄_p is *ray-null* on T_p∖0, then Λ_p(f) = β_p f(p)
    with β_p = Σ_k ν_pk t_pk, where h_pk = h̃_pk + t_pk p for a fixed complement. Ray-null means that
    on every ray ρ the weight wt(ρ) = Σ_{z∈ρ} ν(z)|z| vanishes.
- (F2) If Σ_i c_i σ(⟨b, z_i⟩) = 0 for all b, then wt(ρ) + wt(−ρ) = 0 for every ray. To see this,
  compare the gradient jumps across z^⊥. If all z_i lie in a closed orthant, every ray has weight 0.

*Step 1 (one centre).*
- Let P₀ be the base points with φ(p) = 0, i.e. e ∈ Top(p) (*dead*), and P₊ the others (*live*).
- Then Λ(σ(G_a)) = D(a) + Σ_{p∈P₊} Λ_p(σ(G_a)), where D(a) = Σ_{p∈P₀,k} ν_pk σ(⟨a, φ′(p;h_pk)⟩)
  has all its points in the orthant.
- For live p, Λ_p(σ(G_a)) is ⟨a, U_p⟩ on {⟨a,φ(p)⟩ > 0}, 0 on {< 0}, and
  Σ_k ν_pk σ(⟨a,φ′(p;h_pk)⟩) on the wall W_p = φ(p)^⊥. Here U_p = Σ_k ν_pk φ′(p;h_pk).
- *Richness of V*, needing only vectors of support ≤ 2: the rays ℝ₊φ(p), p ∈ P₊, are distinct
  and differ from every ray ℝ₊φ′(q;h), q ∈ P₀.
- Cross W_p at a generic point. Everything else is linear nearby and the total vanishes on both
  sides, so U_p = 0, the rest vanishes near the wall, and on the wall
  (1) Σ_k ν_pk σ(⟨a, φ′(p;h_pk)⟩) = 0 for all a ∈ W_p.
- Then D ≡ 0. For dead q, φ′(q;h) depends only on T = Top(q) and u = (h_c − h_e)_{c∈T∖e}, and its
  ray determines (T, ray of u) when u ≰ 0. So by (F2):
  (2) for each T ∋ e, the image of Σ_{Top(q)=T} ν_q under h ↦ u is ray-null off {u ≤ 0}.

*Step 2 (unpacking (1)).*
- For a ∈ W_p, ⟨a, φ′(p;h)⟩ = ℓ(h) + S(h). Here ℓ(h) = ⟨w, y_h⟩ with w arbitrary subject to
  ⟨w, y_p⟩ = 0, and S(h) = Σ_{v∈V_p} a_v σ(⟨v,y_h⟩) with V_p = {v : ⟨v,y_p⟩ = 0}. The two sets of
  coefficients are independent.
- Apply (F2) to the points Ψ(h) = (y_h mod y_p, (σ(⟨v,y_h⟩))_{v∈V_p}). Ψ is injective on T_p.
- A point with a positive σ-coordinate has no antipodal partner. Neither does a point with all
  σ-coordinates 0 that lies off V_p^⊥.
- So ν̄_p is ray-null outside V_p^⊥.
- With P, Z, N = {c ≠ e : p_c >, =, < p_e}:
  - if N ≠ ∅, V_p^⊥ = 0 in T_p, because V_p contains |y_n|e_c + y_c e_n for c ∈ P, n ∈ N;
  - if N = ∅, V_p^⊥ = {h : h_c = h_e for c ∈ Z}.

*Step 3 (all centres).*
- *p takes ≥ 3 values.* Take e at a middle value. Then ν̄_p is ray-null on T_p∖0, so
  Λ_p = β_p f(p). By (F1) applied to each inner neuron, U_p = β_p φ(p). Since U_p = 0 and
  φ(p) ≠ 0, β_p = 0. So Λ_p = 0.
- *p ≡ 1_T.*
  - For e ∉ T, ν̄_p is ray-null outside A_T = {h constant on T^c}, and h ↦ h|_T mod 1 is injective
    on A_T.
  - For e ∈ T use (2). The other dead points with top set T take ≥ 3 values and have ray-null ν̄,
    and images of ray-null measures are ray-null. So the image of ν̄_p in ℝ^T/ℝ1 is ray-null off
    {h_e = max_T h}, and over all e ∈ T it is ray-null off 0.
  - Hence ν̄_p is ray-null on T_p∖0, and β_p = 0 as before, using a live centre e ∉ T. ∎

**Check** (scratch `lgen/dense.py`, `sep.py`, `sep3.py`).
- Probes: S₅-symmetrised germs at all multi-level points of {0,1,2}⁵, in all directions of
  {0,1,2}⁵ (972 probes).
- Random general neurons span rank 252. Random generalized stars span 251.
- The one missing functional is a mixed second difference at 1_{012}. It is detected by
  σ(2σ(x₀−x₃) − 3σ(x₁−x₃) + σ(x₂−x₃) + 2σ(x₄−x₃)), a star that is *balanced* at 1_{012}
  (G = 0 there, with a live germ). This is exactly the mechanism of Step 2.
- With it, the stars span all 252, and max₅ lies in their span on these probes.
- Random dictionaries rarely contain balanced stars. This is why the finite tests of §16.1 looked
  like separation.

**Consequences.**
1. No finite germ certificate, at any grid, proves (L_gen). The method of §10 (a certificate Λ
   killing the cheap class) works for braid stars only because braid stars + R1h are *not*
   locally dense. The jump is between first-layer normals of support 2 (braid) and support 3.
2. The span tests of §16.1 certify only their own dictionaries. For a fixed set of evaluation
   points, a large enough dictionary of stars matches max₅ there.
3. (L_gen) is therefore a genuinely *global* statement, and could be false. Since all the cheap
   neurons' local behaviour is free, a proof must use that an identity is exact on all of ℝ⁵ with
   finitely many neurons. Example: bookkeeping along the ten arcs {x_a = x_b = x_c on top}, where
   centres a, b, c contribute constant germs and centres d, e piecewise-constant ones.
4. If (L_gen) is false, random 5-face restriction alone cannot give a superlinear w₂ bound for
   general networks. The cheap class must then be cut down using that one global neuron
   restricts to related stars on different faces.

### 16.3 Level 4 exactly, and where finiteness must enter

**Proposition (max₄ from twelve stars; proved by exact check).**

  4 max(x₀,…,x₃) − Σx = (2/3) Σ_{e≠c} σ( Σ_{a∉{e,c}} σ(x_a − x_e) − σ(x_c − x_e) )
                         − (1/3) Σ_{ab|cd} |x_a + x_b − x_c − x_d|.

- There are 12 braid-star neurons, one per ordered pair (e, c), plus three matching terms in R1h.
- `code/verify_max4_stars.py` checks it exactly on all 420 rays of the 21-hyperplane arrangement
  that contains every kink. This suffices, since both sides are linear on its cells. The check is
  in CI.
- So the level-5 obstruction of Theorem L has no level-4 shadow, even in the braid model.

**Where a centre's stars can have defects.**
- A star at e is 0 on R^e (x_e maximal).
- On int L^e = {x_e < x_c for all c ≠ e} every inner neuron is active, so G is linear and σ(G) is
  one ReLU of a linear form, which has no defect.
- So the defects (non-R1h behaviour) of centre-e stars lie in {x_e neither strictly maximal nor
  strictly minimal}.
- Consequence: max(0, y₁, y₂, y₃) = max₄ − x_e is not a combination of centre-e stars, because its
  Y-ridge y₁ = y₂ = y₃ > 0 lies in int L^e. Already at level 4, several centres are needed.

**How finiteness enters (the only way around Theorem N).**
- At a generic point q of a stratum, the only inner neurons of a fixed finite network that are
  balanced (⟨w, q⟩ = 0) are those whose first-layer normal w is orthogonal to the whole stratum.
- Example: on the plane Π_{abc} = {x_a = x_b = x_c}, at generic q, these are the centre-e stars
  with e ∈ abc and normals supported in abc∖e. A centre d ∉ abc can be balanced only at isolated
  points of Π_{abc}.
- At generic points of the arc where abc is on top this recovers Lemma G2 at a 3-face. Elsewhere on
  Π_{abc} it gives conditions on the neurons that vanish on whole sectors.
- Theorem N's densifying stars are balanced at chosen special points. These are the braid rays 1_T,
  where V_p^⊥ is largest.
- So a proof of (L_gen) must use germ data along *continuous families* of points, where a finite
  network is generic almost everywhere. Example: integrate a germ functional over an arc, so that
  the finitely many balanced points have measure zero. Such continuous certificates are not covered
  by Theorem N. Finding one is the open problem.

**A further finite test** (scratch `lgen/span7.py`, uninformative by Theorem N): stars with 2 to 5
terms, normals e_c or e_c + e_{c′}, coefficients ±1. 564 orbit representatives give rank 161 against
162 with max₅.

### 16.4 (L_gen) reduced to one two-centre neuron; closed families fail

**Reduction (proved).** The 6-term braid identity of §5 is

  max₅ = L + ½|m₀₁−m₂₃| + ¼|m₀₃−m₃₄| + ¼|m₁₄−m₂₄| − ¼|F| − ¼|F∘τ| + ¼|m₀₄+m₁₄−m₂₄−m₃₄|,

with τ = (0 3)(1 2) and

  F = m₀₃ − m₃₄ + m₁₄ − m₁₂ = [σ(x₀−x₃) − σ(x₄−x₃)] + [σ(x₄−x₁) − σ(x₂−x₁)].

- m₀₃ − m₃₄, m₁₄ − m₂₄ and m₀₄ + m₁₄ − m₂₄ − m₃₄ are braid stars, at centres 3, 4 and 4.
- |m₀₁ − m₂₃| = 2 max(x₀,…,x₃) − m₀₁ − m₂₃, and max₄ is a combination of braid stars plus R1h
  (§16.3).
- |g| ≡ 2σ(g) modulo R1h.

So, modulo span{σ(braid stars)} + R1h,

  max₅ ≡ −½ (σ(F) + σ(F∘τ)).

F is a sum of two braid stars, at centres 3 and 1, sharing the element 4. Hence, with
W = span{σ(generalized stars)} + R1h:

  **(L_gen) ⟺ σ(F) + σ(F∘τ) ∉ W.**

By Theorem L this neuron pair is not in the braid-star span. The whole question is whether
generalized stars can produce it.

**Closed families do not contain it** (scratch `lgen2/aligned_fast.py`, `aligned_span.py`; rank
mod p = 2³¹−19).
- A* is the S₅-closure of 9 normal types (braid, x_a+x_b−2x_e, x_a+x_b−x_c−x_e, x_a+x_b+x_c−3x_e,
  Σ_{c≠e}x_c−4x_e, …), 220 hyperplanes in all.
- The family: every star at a centre with ≤ 4 terms, normals in {0,1}⁴ ∪ perm(2,1,0,0),
  coefficients in {±1,±2,±3}, such that every subset sum of its terms has its hyperplane in A*.
  Such a star has all its kinks in A*.
- That gives 960 S₄-classes. With R1h(A*), their S₅-orbit sums span only 110 dimensions, against
  2139 S₅-orbits of rays of A*. max₅ is not in the span; with 3 terms the figures are 83 and
  not in span.
- So families of stars with kinks in a fixed arrangement are very far from dense. Theorem N's
  density needs stars balanced at arbitrary points, so zero sets through ever-new hyperplanes.
- This does not decide (L_gen), since an identity may use any finite arrangement. But it points to
  the right object: for a finite arrangement A, the span S(A) of stars with kinks in A.
- The separating functionals on the rays of A* exist from ray-entry level 6 on. Their support is
  large (about 70 ray orbits), so no clean certificate is visible yet.

### 16.5 No analytic certificate exists, and level 4 is flexible

§16.2 ruled out finite germ certificates. This section rules out the other natural certificate
types, so that no option from the end of §16.1 remains. Write S for the unit sphere of
X = ℝ⁵/ℝ1 and W = span{σ(G) : G generalized star} + R1h.

**Theorem N′ (uniform density; proved).** W is dense, in the sup norm on S, in the space of all
continuous positively homogeneous functions on X. Hence no finite signed measure μ with μ(W) = 0
has μ(max₅) ≠ 0. This covers integrals of values over sets of any dimension and pairings
⟨D²f, Φ⟩ with smooth Φ. It also covers arc integrals of values.

*Proof.*
1. *Features.* Fix a centre e, put y = x − x_e1, and take finitely many v_i ≥ 0 that include
   all e_c. Let Φ = (σ(⟨v_i,y⟩))_i. Then Φ ≥ 0, and Φ(x) = 0 exactly on R^e. Every
   G = ⟨c, Φ⟩ (c ∈ ℝ^m) is a generalized star at e.
2. *The full family separates rays off R^e.* Let x, x′ ∉ R^e. Suppose some v ≥ 0 has
   ⟨v,y⟩ > 0 and ⟨v,y′⟩ > 0. If the full feature vectors were proportional, then
   ⟨v,y⟩ = λ⟨v,y′⟩ would hold on an open set of v, so y = λy′. Otherwise the supports of the
   two feature vectors are disjoint, so the vectors are not proportional.
3. *Finitely many features suffice.* Near x₀ ∉ R^e, say with y₁(x₀) > 0, the features with
   v = e₁, e₁+te₂, e₁+te₃, e₁+te₄ (t > 0 small) are active and linear in y, and injective. So
   the ray map Φ̂ = Φ/|Φ| is locally injective. On a compact K ⊂ S∖R^e, cover the near-diagonal
   part by these neighbourhoods (Lebesgue number) and the far part by finitely many separating
   features (step 2). This gives a finite family with Φ̂ injective on K.
4. *ReLU ridges are dense on E = Φ̂(K).* E is compact and lies in the closed positive orthant,
   so E ∩ (−E) = ∅. Given g ∈ C(E), set g(−z) = g(z) on −E, extend by Tietze and symmetrise.
   The result is an even continuous function equal to g on E. The span of |⟨a,z⟩| is dense in
   the even continuous functions, since the cosine transform is injective on even measures
   (Schneider §3.5). So span{σ(⟨a,z⟩)} is dense in C(E).
5. *Functions vanishing near R^e.* Let f vanish on a neighbourhood N′ of R^e, and put
   M = sup_{S∖N′} |f|/|Φ|.
   - Choose a smaller neighbourhood N with |Φ| ≤ δ on N, and take K = S∖N.
   - Approximate g = (f/|Φ|)∘Φ̂⁻¹ on E within ε by A(z) = Σ c_j σ(⟨a_j,z⟩), with |A| ≤ M + ε
     on the whole sphere.
   - Then F = Σ c_j σ(⟨a_j, Φ⟩) = |Φ| A(Φ̂) lies in span σ(generalized stars at e).
   - On K, |F − f| ≤ ε sup|Φ|. On N, f = 0 and |F| ≤ δ(M + ε).
6. *Gluing.* No point of S lies in all five R^e, since that would make all coordinates equal.
   So φ_e = d(·,R^e)/Σ_{e′} d(·,R^{e′}) is a partition of unity with φ_e = 0 on R^e.
   - Then f = Σ_e fφ_e.
   - Each fφ_e is within δ of the function sgn(fφ_e)·(|fφ_e| − δ)₊, which vanishes near R^e.
   - Apply step 5 to each such function. ∎

**Proposition (codimension one and two; proved for pure types).**
1. *Jump functionals on countably many hyperplanes.* Let J_H(f) be the jump of the normal
   derivative of f across H, and let Λ(f) = Σ_H ∫_{H∩S} φ_H J_H(f), with φ_H ∈ L¹ and the sum
   over countably many H. If Λ kills R1h and σ(generalized stars), then Λ(max₅) = 0.
   - Killing σ(⟨w,x⟩) gives ∫ φ_H = 0 for each H.
   - Test with G = εσ(x_a − x_b) + G′ at centre b, where G′ has generic normals and
     coefficients. Then the only wall of σ(G) in the support of Λ is H_ab, with jump ε·1{G>0}.
   - Let ε → 0, then use the features of steps 1–3 and the injectivity of the hemispherical
     transform on odd measures (Groemer, *Geometric Applications of Fourier Series and Spherical
     Harmonics*, §3.4). A measure supported off its antipode with vanishing
     hemispherical transform is 0. So φ_ab = 0 on H_ab∖R^b, and likewise on H_ab∖R^a.
   - Hence φ_ab lives on T_ab = H_ab ∩ R^a ∩ R^b, where J_ab(max₅) is constant.
   - So Λ(max₅) = Σ ∫_{T_ab} φ_ab = Σ ∫_{H_ab} φ_ab = 0.
2. *Transverse functionals along 2-planes.* Let Λ(f) = Σ_L ∫_{L∩S} λ_θ(transverse germ of f),
   over countably many 2-planes L, where λ_θ kills one-hidden-layer germs. If Λ kills R1h and
   σ(generalized stars), then Λ(max₅) = 0. Averaging over S₅, we may assume Λ is symmetric.
   - Planes that are not braid planes are missed by generic stars, and max₅ has no 2-faces
     there.
   - On a braid plane L_abc, max₅ has transverse germ max₃ on the arc A = L ∩ R^a and a linear
     germ elsewhere.
   - Stars centred outside {a,b,c} have one-hidden-layer transverse germs on L.
   - A generic star centred at e ∈ {a,b,c} contributes only on A, through its face restriction
     g₀ to {a,b,c}.
   - Take the face part σ(y_c) − σ(y_b), which gives max₃ = σ(y_b) + σ(σ(y_c) − σ(y_b)).
     Then Λ(σ(G)) = Ψ(max₃), where Ψ = ∫_A λ_θ. So Ψ(max₃) = 0, and Λ(max₅) is a multiple of
     Ψ(max₃), which is 0.
   - Mixtures of these types with each other, or with measures, are not covered by these
     arguments.

**Consequence.** Finite germ functionals (Theorem N), measures (N′), hyperplane-jump integrals and
braid-plane transverse integrals all fail to certify (L_gen). If max₅ ∉ W, the separating
functional is none of these pure types. The most plausible remaining route is an argument that
depends on the representation, for example an extremal argument on a putative identity that uses
finiteness and the convexity of σ: zero-set walls of σ(G) carry jumps of one sign, the sign of
the neuron's coefficient.
*(§22 extends the last type to functionals of the defect data along any countably many 2-planes,
with arbitrary finitely additive weights, point masses at rays included. Theorem B there rules
these out too.)*

**Level 4 is flexible (exact; `code/verify_matching_tropline.py`, in CI).** In four coordinates
let m_A = x₀+x₁−x₂−x₃ and m_B = x₀+x₂−x₁−x₃. Then

  max(0, m_A, m_B) = σ(σ(x₁−x₀) − σ(x₂−x₀) − σ(x₃−x₀)) + σ(σ(x₃−x₂) − σ(x₁−x₂) − σ(x₀−x₂))
                    − σ(σ(x₀−x₂) − σ(x₁−x₂) − σ(x₃−x₂)) − σ(σ(x₁−x₃) − σ(x₀−x₃) − σ(x₂−x₃))
                    − σ(x₂−x₃) + σ(x₁−x₂) + σ(x₀−x₁+x₂−x₃) + σ(x₀−x₂) + x₂ − x₃.

Four braid-star neurons produce a tropical line all of whose kinks lie off the star hyperplanes.
It was found by an L¹-minimal LP over aligned stars, and the script checks it exactly on every ray
of its arrangement. Read as a function on ℝ⁵, it is a W-identity for a cylinder.

**Exact span tests, calibrated.** These are exact ranks mod p = 2³¹−19, using ray values or ≥ 1.25×
(unknowns) random integer points. An apparent "in span" from a floating-point rank turned out to
be a tolerance artefact, so only exact ranks are used.
- On A* (§16.4, 220 hyperplanes): aligned stars plus R1h(A*) have rank 110, and adding max₅
  gives 111.
  - A*-aligned tropical triangles (2D cylinders, 244 classes) alone have rank 66.
  - Triangles and stars together have rank 139, and adding max₅ gives 140.
  - So aligned stars miss even simple cylinders on A*. A negative test on one arrangement says
    little.
- On a richer arrangement: all zero-sum primitive normals with entries in [−2,2], plus star
  normals with v ∈ {0,1,2}⁴, |v| ≤ 4. That is 310 hyperplanes in 10 orbits, with 39 inner
  normals per centre.
  - Aligned stars with ≤ 3 terms and coefficients ±1, ±2 give 1480 S₄-classes. Rank 188, and
    189 with max₅: not in span.
  - With ≤ 4 terms there are 2475 classes, rank 283, and 284 with max₅.
  - With entries in [−3,3] instead (740 hyperplanes, 18 orbits), ≤ 3 terms and coefficients up
    to ±3, there are 2662 classes, rank 323, and 324 with max₅.
  - All of these are exact negatives (scratch `lgen3/rich.py`, python-flint ranks). The span
    grows with the dictionary (110 → 188 → 283 → 323), but max₅ stays outside it every time.

**The Bakaev–Brunck–Hertrich–Stade–Yehudayoff formula** (arXiv:2505.14338, Eq. (2)):
max₅ = ½(P₁+P₂+P₃+P₄+Q−R₁₃−R₁₄−R₂₃−R₂₄). Here each term is a maximum of the forms 2x₅, 2x_i and
x_i + x_j, for example Q = max(2x₅, x₁+x₂, x₃+x₄). It is verified exactly (scratch
`lgen2/bbhsy.py`).
- Every term minus 2x₅ is the support function of a polytope K ⊂ C₅ with vertex 0, so it
  vanishes on R⁵.
- Q − 2x₅ = σ(x₃+x₄−2x₅) + σ(G) with G = σ(x₁+x₂−2x₅) − σ(x₃+x₄−2x₅). That is a single
  generalized-star neuron.
- The neurons for P_i join a segment and a parallelogram that share no vertex, for example
  [2e₅, e₁+e₂] and [e₁,e₃]+[e₁,e₄]. So they are not generalized stars as written.
- So BBHSY does not decide (L_gen). It shows that max₅ − x₅ is a signed sum of support functions
  of polytopes with vertex 0 in the single cone C₅. Those cannot all lie in single-centre W,
  since max(0,y₁,…,y₄) is not single-centre representable.


### 16.6 Consistency across faces reduces to the generalized-star model

§16.2–16.5 asked whether max₅ lies in W at a single face. A global neuron, however, restricts to
*every* face where it survives, with the same coefficients each time. This section makes that
consistency precise. The upshot: for networks built only from generalized stars, consistency is
automatic, and random restriction transfers lower bounds between levels exactly linearly. So
every face-restriction route to a superlinear bound needs (L_gen,k) for some fixed k.

**Notation.**
- W_k = span{σ(G) : G a generalized star on ℝ^k} + R1h(ℝ^k), where R1h has arbitrary hyperplanes.
- (L_gen,k) is the statement max_k ∉ W_k. Equivalently, no two-hidden-layer network for max_k has
  all its second-layer neurons generalized stars, with the one-hidden-layer part counted as a skip
  connection.
- m₀(k) is the least m with max_k = Σ_{j≤m} c_j σ(G_j) + H, G_j generalized stars, H ∈ R1h
  (∞ if there is none).
- Known values:
  - m₀(2) = 0 and m₀(3) = 1, since max₃ = σ(y_b) + σ(σ(y_c) − σ(y_b)) + x_a with y = x − x_a1.
  - 1 ≤ m₀(4) ≤ 12, by §16.3.
  - m₀(k) ≥ μ(max_k) ≥ ⌈k/2⌉ − 1 for all k. The first inequality holds because
    σ(G) = ½|G| + ½G and G ∈ R1h; the second is Theorem 1.1.
  - In the braid analogue (braid stars only), Theorem L gives m₀ = ∞ from k = 5 on. This is why
    the braid proof closes.

**Lemma M (monotonicity; proved).** m₀(k) ≤ m₀(k+1). In particular (L_gen,k) ⇒ (L_gen,k+1),
which extends §16.1(4) to all levels.

*Proof.* Take an identity on ℝ^{k+1} and its germ at p = 1_{[k]}, where coordinate k lies below.
- max_{k+1} has germ max_k(z_{[k]}).
- Take a star centred at e ∈ [k]. A term σ(⟨v, x − x_e1⟩) has ⟨v, p − p_e1⟩ = −v_k. So it is
  inactive if v_k > 0, and has germ σ(⟨v, z − z_e1⟩) if v_k = 0. Hence G(p) = 0, and the germ of
  σ(G) is σ of the sub-star made of the normals supported in [k].
- Take a star centred at k. Every term has ⟨v, p − p_k1⟩ = |v| > 0, so G is affine near p, and
  σ(G) has an R1h germ.
- R1h terms have R1h germs.
- Everything except the R1h part depends only on z_{[k]}. So setting z_k = 0 gives an identity
  for max_k with at most as many star neurons. ∎

**Proposition R (ratio monotonicity; proved).** Let max_d = Σ_j c_j σ(G_j) + H, with G_j
generalized stars, and let n_e be the number of j centred at e. Then
- Σ_{e∈U} n_e ≥ m₀(k) for every k-set U ⊆ [d];
- hence the total number of stars is at least (d/k)·m₀(k), and so m₀(d)/d ≥ m₀(k)/k for
  2 ≤ k ≤ d.

*Proof.* Take the germ at a lexicographic flag point p of (U, ρ), as in Lemma G3.
- *Centre e ∈ U.* p ∈ R^e, so G(p) = 0. Terms with v_c > 0 for some c ∉ U are inactive, and the
  germ is σ of the sub-star on U.
- *Centre e ∉ U.* For v ≠ 0, the zero-sum normal w = v − |v|e_e has w_e ≠ 0 with e ∉ U. By G3,
  ⟨w, p⟩ = 0 iff supp w ⊆ U and w(U) = 0, so ⟨w, p⟩ ≠ 0. Hence every term is strictly active or
  strictly inactive, G is affine near p, and the germ of σ(G) is R1h.
- So the germ is a generalized-star identity for max_U with at most Σ_{e∈U} n_e star neurons.
- Sort n_(1) ≤ ⋯ ≤ n_(d). Then n_(1) + ⋯ + n_(k) ≥ m₀(k), so n_(k) ≥ m₀(k)/k, and
  Σ_e n_e ≥ m₀(k) + (d − k)·m₀(k)/k. ∎

**Corollary (the generalized-star model).** Call a network a *generalized-star network* if every
second-layer neuron is a generalized star, with a first-layer skip connection allowed. For such
networks the least w₂ is m₀(d), and exactly one of the following holds:
- (a) (L_gen,k) holds for some k. Then generalized-star networks cannot compute max_d at all for
  d ≥ k.
- (b) m₀(n)/n increases to a limit ρ ∈ [½, ∞]. Then w₂ is superlinear iff ρ = ∞.

Random restriction inside this model is *self-similar*. It proves m₀(d) ≥ (d/k)·m₀(k) and nothing
more, because each star survives at exactly the faces containing its centre, a fraction k/d. So in
case (b), a superlinear bound for the model needs an argument that is not a face restriction.

**Consistency is automatic.** In a generalized-star network, the face identities of
Proposition R are restrictions of one global identity, so they are consistent by construction.
Conversely, a consistent family of cheap face identities, in which each cheap germ is a
restriction of one global star, is exactly such a network. So the consistency reformulation, for
cheap neurons that are global stars, *is* the question of m₀(d).

*(Incomplete; see §19, Theorem M: a neuron built from null blocks survives at every face with a
non-star germ.)* The only extra freedom in general networks is a global neuron that is not a star but restricts
to stars with *different* centres on different faces. An example is a sum of two star blocks on
disjoint triples, where each block vanishes at faces that do not contain it with probability about
1/3. Its survival probability is of order (k/d)³. How often such neurons can be cheap is an
anti-concentration question of the same type as (C_gen).

**Dichotomy for general networks (conditional; proved from its hypotheses).** Fix k and assume:
- (C_gen,k): every neuron survives with a germ that is not a generalized star with probability at
  most C_k/d², over a random level-k lexicographic flag point.
- (S_k): every neuron survives with a germ outside R1h with probability at most C′k/d.

Then

  w₂ ≥ min( d²/(2C_k), d·m₀(k)/(2C′k) ).

*Proof.* At every face, either some survivor is not a star, or the survivors form a
generalized-star identity for max_U and so number at least m₀(k). Hence
w₂·C_k/d² + w₂·(C′k/d)/m₀(k) ≥ 1. ∎
- If (L_gen,k) holds for a fixed k, the second term is void (m₀(k) = ∞), so (S_k) is not needed,
  and w₂ ≥ d²/C_k. This is the template of §16.
- Suppose instead C_k ≤ Ck² uniformly and m₀(k) ≥ c·k^{1+α}. Then k = d^{1/(2+α)} gives
  w₂ ≳ d^{(2+2α)/(2+α)}, for example d^{4/3} when α = 1. By Proposition R, however, such a
  growth of m₀ cannot itself come from face restriction.
- (S_k) is not proved, not even in the braid model, where stars attain exactly k/d. The braid proof
  never needed it, because Theorem L makes the second alternative empty.

**κ₅-content cannot count (exact example).** A generalized star at centre e with shadow w has ray
values σ(G)(1_S) = σ(w(S)) for e ∉ S and 0 for e ∈ S. So

  κ₅(σ(G)) = −δ⁴(σ∘w),  where δ⁴h = Σ_{S⊆[4]} (−1)^{4−|S|} h(S) on [5]∖e.

- *Symmetric shadows carry nothing.* If w = W·1, then σ(w(S)) = |S|σ(W) is modular, so κ₅ = 0.
  Hence, by Lemma G4, stars with symmetric shadows (for example S₄-invariant normal multisets)
  never give max₅: this proves (L_gen) for that subclass. Content needs asymmetric shadows.
- *Content is cheap globally.* Take the order-canonical braid stars
  G_e = Σ_{c<e} σ(x_c − x_e) − Σ_{c>e} σ(x_c − x_e) on ℝ^d.
  - Each survives at every face U ∋ e. At U = {u₀ < ⋯ < u₄}, the centre u_j has a shadow with j
    entries +1 and 4 − j entries −1, and κ₅ = 0, 1, 2, 1, 0 for j = 0, …, 4 (exact).
  - So ¼Σ_e σ(G_e) has κ₅ = 1 = κ₅(max₅) at every 5-face, using d consistent global neurons.
  - Hence no argument that uses only the content of the cheap germs, even with cross-face
    consistency, beats linear. Since content is linear in the coefficients, it gives no count at a
    single face either. Full membership in W_U must be used, which is (L_gen,k)-type information.

**Theorems N and N′ hold at every level.** Both proofs are written for ℝ⁵/ℝ1, but I re-read
them and found no step that uses k = 5:
- N′, step 3 uses the k − 1 features e₁ and e₁ + te_c (c ≠ e, 1).
- N′, step 6 uses only that no point lies in every R^e.
- N, Steps 2–3 use only the level sets P, Z, N of p, a middle value, and V_p spanning y_p^⊥.

So for every k ≥ 3, W_k is locally dense and uniformly dense. Raising k creates no finite germ
or measure certificate for (L_gen,k).

*(Correction, §19: (C_gen,k) as stated here is false. The global question must be asked for the
enlarged cheap class 𝒞′ = generalized stars or linear, plus null blocks, unless σ(𝒞′) ⊆ W_k, which
is open. §20 enlarges it to 𝒞″ at reverse-lex points, for bounded supports.)*

**Where the general case stands.** Every face-restriction route reduces to one concrete global
question: *for some k, can no two-hidden-layer network compute max_k when each second-layer
neuron vanishes on a cone R^{e_j} = {x_{e_j} maximal}?*
- If yes for some k (case (a)), then together with (C_gen,k) the bound is w₂ = Ω(d²).
- If no for every k (case (b)), random restriction gives at most linear bounds for general
  networks, unless m₀ is superlinear. Proposition R shows that superlinear m₀ would need a
  different, non-restriction argument.
- Certificates of every local and analytic type are excluded (Theorems N and N′, at all levels).
  Every exact identity known at k = 5, namely BBHSY and the 6-term identity of §5 and §16.4, uses
  non-star neurons as written.

## 17. (C_gen): which random point, and what carries over (2026-12-26)

The template of §16 needs (C_gen): every neuron survives with a non-star germ with probability
O(1/d²). The template works with *any* distribution of generic points of the faces F_U. In the
braid model all natural choices agree, since the cell of a point depends only on the order of its
coordinates. For general normals they differ, and the choice decides which half of the braid
machinery survives.

**Lemma RL (reverse-lexicographic points; proved).** Fix a flag (U, ρ) with prefix sets
F₀ = U ⊂ F₁ ⊂ ⋯, and put p(t) = Σ_j t_j 1_{F_j} with 0 < t₀ ≪ t₁ ≪ t₂ ≪ ⋯. So the gaps grow
downward, the reverse of Lemma G3. For a zero-sum normal w:
- if supp w meets W = [n]∖U, then ⟨w, p⟩ has the sign of −w_low, where low = low(w) is the lowest
  element of supp w;
- if supp w ⊆ U, then ⟨w, p⟩ has the sign of w(U).

*Proof.* The sign is that of w(F_j) at the largest j with w(F_j) ≠ 0. That is the level just
before low(w) enters, where w(F_j) = −w_low. ∎
- ⟨w, p⟩ = 0 iff supp w ⊆ U and w(U) = 0. So p is generic in F_U, and Lemma G2 applies.
- So a first-layer neuron σ(⟨w,·⟩) is *on* at p iff the lowest element of its support is
  negative.
- Checked on 3157 random normals with exact arithmetic (scratch `cgen/revlex.py`).

**Theorem R_hyp (Prop. T and Theorem R for all first layers; proved).** Take random
reverse-lexicographic flag points at level k. Then Prop. T and Theorem R of §12 hold verbatim for
every translation-invariant neuron, of any support:

  F(G) ≤ max(C_R(k), k(k−1)) / (n(n−1)),

where C_R(k) is the supremum of m(m−1)F over reflected neurons on m ≥ k+1 elements.

*Proof.* Read the flag top-down, so that the lowest element is revealed first.
- D(P_s) = Σ_w a_w [w on] w(P_s) + λ(P_s) involves only normals with w(P_s) ≠ 0, that is, normals
  with an element below P_s. Their lowest element is already revealed, so their status is known.
- Removing z ∈ P_s decides the remaining normals through z: z is now their lowest element. So
  the blocked set B(P_s) is determined by τ_n, …, τ_{s+1}, and Prop. T holds.
- At the first bad level m, the residual is the neuron on P_m formed by the original normals
  inside P_m, plus the decided contributions absorbed into its linear part. It is in the same
  class, with the same supports, and with the same Q.
- The rest is §12 word for word. ∎

**Reflected neurons: the charge rule (proved).** Let H on E be reflected, with blocked set ⊆ {y}
and c = f_y, where f_z is the condition when z is the lowest element of E. Fix U ⊆ E and put
W′ = E∖U. Then V holds iff every z ∈ W′ satisfies

  Σ_{w ∋ z : low(w) ≠ z, sgn w_low ≠ sgn w_z} a_w |w_z| = −c·[z = y].

*Proof.* The gradient coordinate at z is ℓ_z = f_z + Σ_{w∋z} a_w w_z ([w_low < 0] − [w_z < 0]),
and the bracket is +1 or −1 exactly when the signs of w at low(w) and at z differ. ∎
- Only the *traces* w ∩ W′ with |w ∩ W′| ≥ 2 matter: elements of U are never lowest.
  - A trace of one sign is *dead*. The gen-star normals centred in U are exactly those with dead
    traces, which matches their survival rate k/d.
  - The conditions are local to the components of the trace hypergraph, so
    P(V | U) = Π_K φ(K), as in §12.
- Braid normals give §12's rule: z is charged q(z, elements below z).
- A pair trace from w has charges a_w|w_a| and a_w|w_b| at its two ends. It is symmetric iff
  |w_a| = |w_b|, which holds when w(U) = 0.
- If no normal lies inside U, the germ at U is linear. So Q forces a normal ⊆ U.
- Checked against direct gradients on 27240 flags of random reflected neurons with supports 2–3:
  0 mismatches (scratch `cgen/reflect.py`).

**The obstruction: merged hyperplanes give an asymmetric in-star (exact).**
- *Construction.* Take u ∈ U, a hub h and leaves x₁, …, x_D in W, with normals e_h − e_{x_j}
  (coefficient ε_j) and 2e_h − e_{x_j} − e_u (coefficient −ε_j). Here ε_j = ±1, half of each, and
  λ is reflected.
- *Merging.* At every reverse-lex point the two normals of a leaf have the same lowest element
  with the same signs, so they are on together. Their charges combine:
  - a leaf receives ε_j − ε_j = 0, so the leaves are *free*;
  - the hub receives −ε_j from each leaf below it.
- *Value.* φ is the probability that the leaves below h form a balanced set:

    φ = (1/(D+1)) Σ_i C(m,i)²/C(2m,2i) = 4^m / ((2m+1)·C(2m,m)) ~ √(π/2)·D^{−1/2},  D = 2m.

  The closed form follows from C(m,i)²/C(2m,2i) = C(2i,i)C(2m−2i,m−i)/C(2m,m) and
  Σ_i C(2i,i)C(2m−2i,m−i) = 4^m. It matches brute force over gradients for D = 2, 4, 6 (scratch
  `cgen/instar.py`).
- *Interpretation.* The free leaves leave the hub with a random subset-sum condition. The
  Erdős–Littlewood–Offord bound O(r^{−1/2}) is sharp for it.
- *Consequence.* Φ′ (φ ≤ C₀/e) fails in this model. The braid proof breaks at the step of Theorem H2 with
  no hub in U, which pays P(Q) ≤ 20e/n² with φ ≤ C/e. There the hub h may lie in W′.
- *But (C_gen) itself is not violated.* Every normal contains h, so with h ∉ U no normal lies inside
  U, and Q fails. The obstruction is to the proof, not to the statement.

**Other random points.**
- *Lexicographic (Lemma G3).*
  - Given U, normals with w(U) ≠ 0 are decided by U. A normal with w(U) = 0 is on iff the
    *first* (highest) element of its W-support is positive.
  - Pair traces are then zero-sum, hence symmetric. The in-star becomes an ordinary braid star
    with β vanishing off h, so Ψ′ applies (rigid).
  - But statuses depend on the highest elements, so the top-down reading is not causal and
    Theorem R's mechanism is lost. That mechanism ends the process at U, so the residual still
    carries Q.
  - The bottom-up reading is causal, with a clean forward recursion (the first element v is valid
    iff β_v + Σ_{w∋v, w_v>0} a_w w_v = 0). But it puts Q at the start.
  - A hybrid point (lexicographic top gap, reverse-lex below) also gives symmetric pairs, and is
    also not causal top-down.
- *Continuous* (x_U = 1, x_W i.i.d. uniform on (0,1)): every hyperplane is crossed separately.
  - *Window lemma (corrected 2026-12-26).* Fix x_{W∖v}. Crossing a threshold changes ℓ_v by the summed
    coefficient a_w w_v of the normals with that threshold. So two adjacent gaps separated by a
    threshold with nonzero change are never both valid. The earlier claim "at most one gap" does
    not follow: in the in-star below, both sides outside the band can be valid.
  - For the in-star, each leaf must avoid (or, depending on λ, hit) the band
    [2x_h − 1, x_h). So φ ≤ E(1 − min(x_h, 1 − x_h))^D ≤ 2/(D+1) for every λ (proved).
    Monte Carlo gives D·φ ≈ 1.5 (scratch `cgen/instar_cont.py`).
  - No chain rule is known for this model.

So the choice is between recursion (reverse-lex) and rigidity (continuous or lexicographic).

**What would close reflected (C_gen) in the reverse-lex model.**
- *Conjecture Φ″ (hub-robust).* There is C₀ such that φ(K) ≤ C₀/(1 + min_h e(K − h)) for every
  connected trace hypergraph K (one exceptional vertex). Here e counts live traces.
- *Consistency checks.*
  - In-star: min_h e(K − h) = 0, so the bound is vacuous.
  - In-K_{2,D} (two hubs, each charged by all leaves): φ = 2/(D+2) exactly for D = 4, 8, …, 128,
    against min_h e = D (scratch `cgen/inK2D.py`).
  - Asymmetric in-tree (root ← child ← s leaves): φ ≍ s^{−1/2} by the in-star computation, and
    min_h e = 0 at h = child.
  - Braid: Ψ′ implies Φ″.
- *Expected use (not written out).* A hub argument with two or three levels, as in H2.
  - With U ∩ H = ∅, Q needs a normal avoiding the hubs H, so P(Q) ≤ 20·e(Γ − H)/n².
  - Pay this with φ ≤ C₀/e(Γ − U − h).
  - Hubs of Γ − H are handled as in H2's second level.
- *Slack.* Normals of support ≥ 3 lie inside U with probability ≤ (k/n)³, one factor of n better
  than braid normals. Asymmetric pairs come only from such normals.
- *Weaker exponents.* Φ″ with C₀(1 + min_h e)^{−θ}, θ > 1/2, would give (C_gen) at n^{−2θ}, and so
  w₂ ≥ c·d^{2θ} given (L_gen,k).

**Status of the general case after §17.** *(Superseded in part by §19: the target (C_gen) is false
as stated. Everything below applies to the repaired target (C_gen′), and after §20 to (C_gen″)
in the bounded-support model.)*
- Proved:
  - the reduction of (C_gen) to reflected neurons (Theorem R_hyp), for all first layers;
  - the charge rule for reflected neurons;
  - the factorisation over trace components.
- Shown false: the direct analogue of Φ′ in this model (the asymmetric in-star).
- Open:
  - Φ″, or a chain rule for the continuous model;
  - (L_gen,k) for some k (§16.6).

## 18. Pair traces: two-way weights are harmless, and the hub-robust bound holds up to logs (2026-12-26)

This section treats the first case left open by §17: every live trace is a pair. The reflected charge
rule then becomes a random-order problem on a *mixed* weighted graph.

**Setting.**
- q_{z←x} is the charge z receives when x lies below z.
  - The in-neighbours of z are N⁻(z) = {x : q_{z←x} ≠ 0}, with r_z = |N⁻(z)|.
  - The out-neighbours of x are N⁺(x) = {z : q_{z←x} ≠ 0}, with d⁺_x = |N⁺(x)|.
  - The number of arcs is A = Σ_z r_z, and N⁻[z] = {z} ∪ N⁻(z).
- An order is valid if β_z + Σ_{x ∈ N⁻(z) below z} q_{z←x} = 0 for every z. φ_β(K) is the
  probability that a uniform order is valid.
  - The backward recursion φ(S) = (1/|S|) Σ_{δ_v = 0} φ(S − v) holds as in §13.
  - Reversal gives φ_β = φ_{−δ} with the same arcs. So asymmetry cannot be reversed away.
- A pair trace {a, b} of §17 gives q_{b←a} = Σ_w a_w|w_b| and q_{a←b} = Σ_w a_w|w_a|, summed
  over the normals w with that trace and opposite signs at a and b.
  - An arc is *two-way* if both directions are nonzero, and *one-way* otherwise.
  - A single normal always gives a two-way arc.
  - A one-way arc needs a cancellation between at least two normals with the same trace and
    different ratios |w_a| : |w_b|. So at least one of them has w(U) ≠ 0 and support ≥ 3.

**18.1 Theorem Ψ′_bi (proved).** Suppose every arc is two-way: the support is symmetric, and the
weights in the two directions are arbitrary and nonzero. Suppose β vanishes off at most one vertex.
Then

  φ_β(K) ≤ Π_C 3/(3 + e(C) + u(C) + ℓ(C)) ≤ 3/(3 + e(K)),

with e, u and ℓ computed as in §15 on the support graph.

*Proof.* The proof of Theorem Ψ′ never uses q_{xv} = q_{vx}. It uses the weights only through
"q_{x←v} ≠ 0 for every neighbour x of v", which is exactly the two-way condition. The places are:
- Step 1: removing the top vertex keeps β, which holds for any charges.
- Step 3: a balanced neighbour x of v becomes unbalanced, because δ_x(K − v) = −q_{x←v} ≠ 0.
  A non-neighbour is unaffected, because q_{x←v} = 0.
- Step 6: a fixer leaves w with the single in-neighbour v′, so β_w + q_{w←v′} = 0.
- Step 7(a): an x ≠ y that is balanced in K − v, with q_{x←w} ≠ 0, has another in-neighbour. That
  in-neighbour is a neighbour off {v, w}.
- Step 7(b): an x adjacent to v that is balanced in K − v is unbalanced in K, since q_{x←v} ≠ 0.
  In the "first kind" case, a non-neighbour x of v has q_{x←v} = 0, so C stays balanced in K. ∎

Checks, in exact arithmetic (scratch `cgen/bi_exh.py`, `cgen/bi_rand.py`):
- all 328 104 two-way instances on 4 vertices, with weights ±1 in each direction and
  β_y ∈ {0, ±1, ±2, 3};
- 27 500 random instances on 5–7 vertices, with weights in {±1, ±2}.

In both, max φ/ψ = 1 and the max LI ratio is 1. So unequal weights cost nothing; only one-way
arcs, which need a cancellation, matter.

**18.2 The in-star does not need its anchor in U (exact).** Take the in-star of §17, but with
u ∈ W′. Its traces are now {h, x_j} and {h, x_j, u}.
- The charges are:
  - x_j receives ε_j·[u < h < x_j];
  - h receives ±Σ_{x_j < h} ε_j, with sign + if u is below h and − otherwise;
  - u receives −Σ_{x_j > h} ε_j when h < u.
- If u is above h, the leaves are free, and the order is valid iff Σ_{x_j < h} ε_j = 0. If u is
  below h, every leaf must lie below h.
- As in §17, half the ε_j are +1 and half are −1, so Σ_j ε_j = 0. This is used in h's charge when
  u < h: the normals 2e_h − e_x − e_u then add −2Σε_j = 0. Without this balance the formula fails.
- Hence

    φ = 1/(D+2) + Σ_j (D+1−j)·z_j / ((D+1)(D+2)) ≍ D^{−1/2},

  where z_j is the probability that a random j-set of leaves is balanced.
- Direct gradients give 7/12, 13/30 and 99/280 for D = 2, 4, 6, which match the formula
  (scratch `cgen/instar_uW.py`).
- *Consequence.* The obstruction also lives in 3-traces. It is not an artefact of conditioning on
  U, and averaging over U does not remove it. Only its pair form needs the anchor in U. (This
  qualifies the "Slack" remark of §17.)
- Q still fails, since every normal contains h.

**18.3 One-step peeling fails for one-way arcs (by examples).**
- *Potentials that count u at an in-hub fail.* Take the fixer in-star: a hub charged +1 by m
  sources and 1 − m by one more source. It has m fixers.
  - With X = e_two-way + u + ℓ, LI fails for m ≥ 4: the ratios are 1.056, 1.095, 1.125 and 1.148
    for m = 4, …, 7 (scratch `cgen/fixer.py`).
  - Y = A − r_max + u fails in the same way (`cgen/arcpot.py`).
- *Potentials that ignore one-way arcs fail.* Take three vertices:
  - a source s with q_{z←s} = −1;
  - a two-way edge z–w with q_{w←z} = −1 and q_{z←w} = 1;
  - β_w = 1.

  All three vertices are balanced, and the LI ratio is 10/9. In truth K − w has φ = 1/2, but the
  potential gives 1 (`cgen/mixpot2.py`).
- Still, φ ≤ Π 3/(3 + e_two-way + u′ + ℓ′) held in every test, where u′ and ℓ′ ignore vertices with
  one-way in-arcs. So, as for Φ⁺ in §13, the bound may be true but needs another proof. The
  argument below avoids potentials altogether.

**18.4 Anti-concentration lemmas (proved, for every β and every mixed graph).** Realise the order
by i.i.d. uniform labels λ.

- *Lemma E (exchangeability).* If r_z ≥ 1, then P(z valid) ≤ 2/3. Conditions at vertices whose
  closed in-neighbourhoods N⁻[z] are pairwise disjoint are independent.
  - Proof: given the relative order of N⁻(z), z's slot among the r + 1 slots is uniform, and z's
    condition depends only on that slot. Consecutive slots differ by some q_{z←x} ≠ 0, so no two
    adjacent slots are both valid (as in Lemma 1 of §9).

- *Lemma W (window over out-neighbours).* For every v, with d = d⁺_v,

    φ ≤ H_{d+1}/(d+1) ≤ (1 + ln(d+1))/(d+1).

  - Proof: fix all other labels. Suppose two positions of v are valid and an out-neighbour c lies
    between them. Then c's charge differs by q_{c←v} ≠ 0 between the two orders, so c is invalid
    in one of them. Hence the valid λ_v lie in one gap of {λ_c : c ∈ N⁺(v)}. The expected largest
    of the d + 1 gaps is H_{d+1}/(d+1).
  - In-neighbours do not constrain v this way. That is why the in-hub of the in-star is cheap.
  - Checked by brute force: 4603 configurations, 0 violations (scratch `cgen/window_check.py`).

- *Lemma LO₁ (one in-hub).* For every z, φ ≤ 4√2/√r_z.
  - Given λ_z = s, the indicators [λ_x < s] for x ∈ N⁻(z) are i.i.d. Bernoulli(s). z needs
    Σ q_{z←x}[λ_x < s] = −β_z.
  - Write a Bernoulli(p) variable with p ≤ ½ as η·b, where η ~ Bernoulli(2p) and b is a fair
    coin. For p > ½, use 1 − ξ instead.
  - Given η, Erdős's Littlewood–Offord bound gives at most C(m, ⌊m/2⌋)·2^{−m} ≤ m^{−1/2}, where
    m = #{η = 1} ~ Bin(r_z, 2p).
  - With Chernoff, P(z valid | s) ≤ e^{−rp/4} + (rp)^{−1/2} ≤ 2(r·min(s, 1−s))^{−1/2}. Integrate
    over s. ∎
  - The in-star of §17 shows that the exponent ½ is sharp.

- *Lemma LO₂ (two in-hubs).* For distinct z₁ and z₂, put r_i′ = |N⁻(z_i) ∖ {z₁, z₂}|. Then

    φ ≤ C/min(r₁′, r₂′),  with C ≤ 110.

  - Work on the event λ_{z₁} = s₁ < s₂ = λ_{z₂}, and reveal L = {x : λ_x < s₁}.
  - L decides z₁'s condition. By LO₁ its probability is ≤ 2(r₁′·min(s₁, 1−s₁))^{−1/2}.
  - Given L, each x ∈ N⁻(z₂) ∖ L is below z₂ independently, with probability
    p = (s₂ − s₁)/(1 − s₁). LO₁ gives ≤ 2(m₂·min(p, 1−p))^{−1/2}, where
    m₂ = |N⁻(z₂) ∖ (L ∪ {z₁, z₂})| ~ Bin(r₂′, 1 − s₁).
  - On the event m₂ ≥ r₂′(1 − s₁)/2, substitute s₂ = s₁ + (1 − s₁)p. The product integrates to
    ≤ 32√2/√(r₁′r₂′).
  - The complement has probability ≤ e^{−r₂′(1−s₁)/8}, which integrates to ≤ 8/r₂′.
  - Add the case s₂ < s₁. ∎
  - In-K_{2,D}, where φ = 2/(D+2) (§17), shows the bound is sharp up to the constant.

- *Lemma LO_t (many in-hubs).* Let z₁, …, z_t each have at least r in-neighbours outside
  Z = {z₁, …, z_t}. Then

    φ ≤ e^{−t/16} + t·e^{−r/16} + (16π(t+1)/r)^{t/8}.

  *Proof.*
  1. Condition on the labels of Z, and keep the t₀ = ⌈t/4⌉ lowest. All of them lie below ½,
     except with probability ≤ e^{−t/16}.
  2. Call their labels s₁ < s₂ < ⋯, and put g_j = s_j − s_{j−1} with s₀ = 0. Reveal [λ_x < s_j]
     for j = 1, 2, … in turn.
  3. Given rounds 1, …, j−1, each in-neighbour x ∉ Z of z_j that lies above s_{j−1} falls below
     s_j independently, with probability p_j = g_j/(1 − s_{j−1}) ∈ [g_j, ½].
  4. Put m_j = #{x ∈ N⁻(z_j)∖Z : λ_x > s_{j−1}} and G_j = {m_j ≥ r/4}. Each G_j is measurable
     with respect to rounds 1, …, j−1. On the event of step 1, s_{j−1} < ½. So the event "each z_j
     has ≥ r/4 in-neighbours outside Z above ½" is contained in ∩_j G_j, and its complement has
     probability ≤ t·e^{−r/16}. Since E[1_{G_j}·1_{z_j valid} | rounds < j] ≤ 4(r·g_j)^{−1/2} by
     LO₁, the tower property gives P(∩_j (G_j ∩ {z_j valid})) ≤ Π_j 4(r·g_j)^{−1/2}.
  5. The spacings are Dirichlet(1, …, 1), so

       E Π_{j≤t₀} g_j^{−1/2} = Γ(t+1)·Γ(½)^{t₀} / Γ(t+1−t₀/2) ≤ (π(t+1))^{t₀/2}.

     If 16π(t+1)/r ≤ 1, then (16π(t+1)/r)^{t₀/2} ≤ (16π(t+1)/r)^{t/8}. Otherwise the bound exceeds
     1 and is vacuous. ∎

  - So many in-hubs cost exponentially.
  - Precisely: suppose φ = λ, and put t* = ⌈16 ln(6/λ)⌉ and r₀ = 32π(t* + 1). Then fewer than t*
    vertices have in-degree ≥ 2r₀. (Otherwise apply LO_t with t = t* and r = r₀: the right side
    is < λ.)

**18.5 Theorem Φ‴_log (proved).** Let h* be a vertex of maximum in-degree, and let
A′ = A − r_{h*} be the number of arcs not entering h*. For every mixed pair graph K and every β,

  φ_β(K) ≤ C·log⁴(2 + A′) / (1 + A′),

with an absolute constant C.

*Proof.* Put λ = φ_β(K) and L = ln(e/λ). Every O(·) below is absolute.
1. *Out-degrees.* By Lemma W, every d⁺_v is O(L/λ).
2. *Second in-hub.* By LO₂ applied to h* and z, every z ≠ h* has r_z = O(1/λ).
3. *Medium in-hubs.* By LO_t, fewer than t* = O(L) vertices have r_z ≥ 2r₀ = O(L). Those other
   than h* receive O(L/λ) arcs in total.
4. *Low in-hubs.* Z′ = {z ≠ h* : 1 ≤ r_z < 2r₀} receives at least A′ − O(L/λ) arcs. So
   |Z′| ≥ (A′ − O(L/λ))/(2r₀).
5. *Greedy.* Say z′ ∈ Z′ conflicts with z ∈ Z′ if N⁻[z] ∩ N⁻[z′] ≠ ∅. For a fixed z, there are at
   most Σ_{x ∈ N⁻[z]} (1 + d⁺_x) ≤ (2r₀ + 1)(1 + O(L/λ)) = O(L²/λ) such z′. So some I ⊆ Z′ has pairwise
   disjoint closed in-neighbourhoods and |I| ≥ λ(A′ − O(L/λ))/O(L³).
6. *Conclusion.* By Lemma E, λ ≤ (2/3)^{|I|}, so |I| = O(L). Hence A′ = O(L⁴/λ), that is,
   λ = O(log⁴(2 + A′)/(1 + A′)). ∎

*Corollaries and remarks.*
- *Hub-robust form.* min_h e(K − h) ≤ e(K − h*) ≤ A′. So Conjecture Φ″ of §17 holds for pair
  traces, up to log⁴. The bound is also robust to any further set of hubs H ∋ h*:
  φ ≤ C·log⁴/(1 + e(K − H)).
  - Here e must count traces with nonzero charge, that is, support pairs that carry an arc.
  - A live trace whose normals cancel in both directions carries no arc. If such traces are
    counted, e(K − h*) ≤ A′ can fail.
  - They impose no condition, so they should not be counted.
- *Braid graphs, any β.* For symmetric weights, A = 2e and A′ = 2e − Δ ≥ e. So
  φ ≤ C·log⁴(2 + e)/(1 + e) for every β. (f(x) = log⁴(2+x)/(1+x) is decreasing up to a constant
  factor, which C absorbs; the same applies in the hub-robust form.)
  - This is Φ′ up to logs, with no restriction on β, by an argument that uses no potential.
  - Ψ′ stays the sharp form when β vanishes off one vertex.
  - The new ingredient compared with §§11–13 is LO_t. It handles the dense high-degree cores that
    Lemma H and Lemma 1* could not.
- *Sharpness.*
  - The in-star shows that A′ cannot be replaced by A: there A = D and φ ≍ D^{−1/2}.
  - Stars show that the order 1/A′ is right.
  - Whether the log⁴ can be removed is open. Numerically, φ(1 + A′) ≤ 2.33 on every graph
    tested (scratch `cgen/asym.py`, `cgen/asym_hill.py`).

**18.6 What this gives, and what remains for (C_gen).**
- *What it gives.* For pair traces, §17's plan needed Φ″. It is now available up to log⁴
  (Theorem Φ‴_log), and with C₀ = 3 when every arc is two-way (Ψ′_bi). In H2, φ ≤ C₀L(e)/e gives
  F ≤ C·L(n²)/n² (§13). So a log⁴ loss would cost only a factor log⁴ d in w₂.
- *Why that is not yet (C_gen).* Pair traces are not a class of neurons.
  - The only zero-sum normals of support 2 are braid normals. So a non-braid normal has a pair
    trace only when the rest of its support lies in U.
  - 18.2 shows that the in-star obstruction also occurs with 3-traces.
  - So the general reflected problem has hyperedge traces.
- *Where the proof uses pairs.*
  1. Lemma W: when v crosses c, c's charge changes by a sum over the normals w ∋ v, c in which v
     and c are the two lowest elements. Whether a crossing is active therefore depends on the
     labels of the other elements of w.
  2. LO₁, LO₂, LO_t: the terms of z's charge from different normals can share tail elements, so
     they are not independent given λ_z. Conditioning on shared tail elements restores
     independence in sunflower-like configurations, but no general argument has been written.
- *Next.*
  - Extend Lemmas W, LO₁, LO₂ and LO_t to trace hypergraphs. Replace r_z by the size of a family
    of normals at z with pairwise disjoint tails, and d⁺ by an expected number of active crossings.
  - Then write the hub argument (H2″) for general supports.

**Independent check of §18 (2026-12-26).** A separate referee pass checked §18 line by line and
found no gap. It verified:
- Ψ′_bi, including one unlisted use of the two-way condition, in Step 7(b), now added;
- Lemmas E, W, LO₁ and LO₂, with every constant recomputed;
- LO_t, where measurability in Step 4 needed the predictable events G_j, now written out;
- every step of Φ‴_log, and both corollaries;
- the exact formula of 18.2, which needs Σε_j = 0, now stated.

Its numerical checks:
- about 46k random two-way instances (n ≤ 9, weights in ±{1,2,3} in each direction): max LI ratio
  exactly 1;
- 3k further two-way instances: max φ/ψ exactly 1;
- random mixed graphs: max φ(1 + A′) = 1.67 and max φ·min(r₁′, r₂′) = 1.0, with 0 violations of
  Lemma W;
- in-K_{2,D}: φ = 2/(D+2) exactly for D ≤ 12;
- the in-star with u ∉ U: φ√D → √(2π)/4.

Scratch: `referee18/`.

**Status after §18.** *(See §§19–20: §18 serves the repaired targets (C_gen′) and (C_gen″). For
3-traces, Φ″ itself fails.)*
- Proved:
  - Ψ′ for two-way weights;
  - Lemmas E, W, LO₁, LO₂ and LO_t;
  - Theorem Φ‴_log, for all mixed pair graphs and all β;
  - braid Φ′ up to log⁴ for all β.
- Shown:
  - the in-star obstruction persists with 3-traces;
  - one-step peeling fails for one-way arcs.
- Open:
  - hyperedge traces (the extension of the lemmas, then H2″);
  - (L_gen,k) for some k (§16.6).

## 19. Merged normals: (C_gen) is false as stated, and the repaired program (2026-12-26)

Setting up hyperedge traces for §18 exposed a flaw upstream of it. A flag point never separates
normals that share a support and a sign pattern. Such normals can be combined into blocks that
vanish near every flag point. A neuron built from these blocks survives at every face, and its
germ is not a generalized star. So (C_gen,k) of §16.6, the target of §§17–18, is false as stated.

This section:
- proves that failure;
- shows that no choice of random point avoids it;
- states the repaired program.

§§17–18 remain valid; only their target changes.

**Definition (null block).** A *null block* on S is a finite family of normals with support S and
the same sign pattern on S, with coefficients a_w satisfying Σ a_w w = 0. Its function is
N = Σ a_w σ(⟨w,·⟩).
- 𝒩_U is the span of null-block functions with S ⊆ U.
- Normals with a common support and sign pattern but Σ a_w w ≠ 0 form a *visible group*, with
  merged vector Σ a_w w.
- The braid model has no null blocks. A zero-sum normal of support 2 is a multiple of e_a − e_b
  or of e_b − e_a, and these have different sign patterns.

**Lemma NB (null blocks are invisible at reverse-lex points; proved).** Let N be a null block on
S, and let p be a reverse-lex flag point of the face U.
- If S ⊄ U, then N ≡ 0 near p.
- If S ⊆ U, then N(p) = 0, and the germ of N at p is N.
- N contributes nothing to any gradient coordinate, nor to the linear part λ^p of any germ.

So if G = G₀ + (null blocks), then G survives at p iff G₀ does, and Ĝ^p = Ĝ₀^p + N_U with
N_U ∈ 𝒩_U.

*Proof.* Suppose S ⊄ U. Every w in the block has support S, so they share their lowest element
and its sign. By Lemma RL they all have the same nonzero sign at p. Near p, then,
N = [all on]·⟨Σ a_w w, x⟩ = 0. If S ⊆ U, then ⟨w, p⟩ = x_U·w(U) = 0. ∎
- At lexicographic points the same holds if, in addition, every subset sum w(T) has one sign
  throughout the block, counting 0 as a sign. For |S| = 3 this already follows from the sign pattern.

**Theorem M (merged neurons survive everywhere; proved).** For d ≥ k ≥ 4 there is a
translation-invariant G ∈ R1h with the following property. At every lexicographic and every
reverse-lexicographic flag point of every k-face U, G(p) = 0, and the germ Ĝ^p:
- is nonzero on every cone R^e, e ∈ U, so it is not a generalized star;
- takes both signs, and σ(Ĝ^p) ∉ R1h.

*Construction.* For a triple S and c ∈ S, put {a, b} = S ∖ c and

  h_{S,c} = σ(2x_a + x_b − 3x_c) + σ(x_a + 2x_b − 3x_c) − 3σ(x_a + x_b − 2x_c).

The three normals share their support and sign pattern, and with coefficients (1, 1, −3) they sum
to 0. So h_{S,c} is a null block. Let G = Σ_{S,c} ε_{S,c} h_{S,c}, with ε_{S,c} = +1 if c = min S
and −1 otherwise.

*Proof.*
1. *Survival.* By Lemma NB, G(p) = 0 and Ĝ^p = Σ_{S⊆U} Σ_{c∈S} ε_{S,c} h_{S,c}. This holds at
   lexicographic points too, since |S| = 3.
2. *Shape of a block.* h_{S,c}(x) > 0 exactly when x_c lies strictly inside the middle third of
   the segment between x_a and x_b. Otherwise h_{S,c} = 0.
   - Put p = x_a − x_c and q = x_b − x_c. If p and q have the same sign, all three normals agree,
     so h = 0.
   - If p > 0 > q, then 2p + q > p + q > p + 2q. Here h = min(2p + q, −p − 2q) when
     2p + q > 0 > p + 2q, and h = 0 otherwise.
   - The case q > 0 > p is symmetric.
3. *Not a star; both signs.*
   - Fix e ∈ U and distinct a, b, c ∈ U ∖ e.
   - Take z_a = 0, z_b = 3, z_c = 3/2 and z_e = 100. Put the remaining coordinates of U at
     −10³, −10⁴, ….
   - Then c lies in the middle third between z_a and z_b. No other element of any triple of U lies
     in the middle third between the other two.
   - So Ĝ = ε_{abc,c}·h_{abc,c} ≠ 0 at this point of int R^e.
   - Choosing whether c is the smallest of a, b, c gives either sign.
4. *σ(Ĝ) ∉ R1h.* Both signs alone would not suffice: σ(x₁) − 2σ(−x₁) takes both signs, yet σ of
   it is σ(x₁). Instead:
   - Label so that c = min{a, b, c} and e ≠ min{a, b, e}. Put any further coordinates of U at
     −10³, −10⁴, ….
   - Only h_{abc,c} has a kink on H = {2z_a + z_b = 3z_c}.
   - At (z_a, z_b, z_c, z_e) = (0, 3, 1, 100), only h_{abc,c} can be nonzero nearby, and
     ε_{abc,c} = +1. So σ(Ĝ) jumps by (2, 1, −3) across H.
   - At (0, 3, 1, 7/5), the block −h_{abe,e} = −6/5 dominates. So σ(Ĝ) ≡ 0 near that point, with
     no jump across H.
   - An R1h function has a constant jump along each hyperplane. ∎

Checks:
- G(p) = 0, with every block unsplit, at 120 exact lexicographic and reverse-lexicographic flag
  points of random 5-faces for each d = 6, 8, 9. The signed G gives the same at 80 more flag points
  for d = 9 (scratch `merged/merged_check.py`, `merged_check2.py`).
- The witness points of step 3, for k = 4, …, 7, every e and both signs (`witness_check.py`).
- Step 4, for k = 4, 5: exact one-sided slopes of σ(Ĝ) along (2, 1, −3) jump by 14 at the first
  point and by 0 at the second (`fix_check.py`).
- Note that every block is ≥ 0, since σ is subadditive. An unsigned sum would therefore have
  σ(Ĝ) = Ĝ ∈ R1h, which is harmless. The signs ε close this loophole; step 4 proves it.

**Consequences.**
- (C_gen,k) of §16.6, with cheap meaning generalized star, is false for every k ≥ 4: G survives
  with a non-star germ with probability 1.
- *A loophole remains.* The template needs only some class 𝒞 with max_k ∉ span σ(𝒞) + R1h.
  - The largest such class is 𝒞_max = {H : σ(H) ∈ W_k}, where
    W_k = span{σ(generalized stars)} + R1h. For it, (L) is exactly (L_gen,k).
  - Theorem M refutes (C_gen) for 𝒞_max only if σ(Ĝ^p) ∉ W_k. That is open. It is a membership
    question of the same global type as (L_gen,k).
- So the template of §16 and the dichotomy of §16.6 are vacuous as stated.
- §16.6 says "the only extra freedom in general networks is a global neuron that is not a star but
  restricts to stars with different centres". This is incomplete: G restricts to a non-star at
  every face.
- Theorem R_hyp, the charge rule and all of §18 stay true as statements. What changes is the target
  they serve.

**Continuous points do not help (remark; checked numerically; see also §20, where near-null
clusters that mix sign patterns give F ≍ k/m against 𝒞′).** Use null blocks of small angle:

  h^δ = σ(⟨u+δv,x⟩) + σ(⟨u−δv,x⟩) − 2σ(⟨u,x⟩),  u = 2e_a + e_b − 3e_c,  v = e_a − e_b.

- For 0 < δ < 1 this is a null block, so Theorem M still applies at flag points. (Its witness
  points must be redone for h^δ. Points on {⟨u, x⟩ = 0} with no other block active work; the
  referee checked this.)
- At a random point with bounded density, a block with S ⊄ U fails to vanish near p only if p lies
  in the wedge between the hyperplanes of u ± δv. That has probability O(δ). With δ ≪ d^{−3}, the
  neuron survives with probability → 1, with the same germs.
- Numerically, with k = 5, x_U = 1 and x_W i.i.d. uniform, the fraction of points at which some block
  split was:

  | δ | d = 10 | d = 14 |
  |---|---|---|
  | 10⁻² | 57/400 | 247/400 |
  | 10⁻⁶ | 0/400 | 0/400 |

  (`merged_check2.py`.)
- So, whatever the distribution of the point, every random-restriction template needs its cheap
  class to contain null-block germs (at least those of small angle). It can contain them by fiat,
  as 𝒞′ below does, or because σ of them already lies in W_k. The flag-point version needs all
  of 𝒩, which has the merit of being a clean algebraic class.

**The repaired program.** *(Correction, §20: at reverse-lex points (C_gen′) below is still false.
Cyclic triples, three classes on one support with different centres and equal merged vectors, cancel
at every reverse-lex point. For supports ≤ d − k the free class there is 𝒩″ (Theorem F of §20), so
the cheap class must be 𝒞″ ⊋ 𝒞′. For unbounded supports even that fails (star sums, §20).)*
- 𝒞′_U = {H + N : H a generalized star or a linear function on ℝ^U, N ∈ 𝒩_U}.
- (L_gen,k′): max_k ∉ span{σ(H) : H ∈ 𝒞′} + R1h(ℝ^k).
- (C_gen′,k): every translation-invariant G has P(G(p) = 0 and Ĝ^p ∉ 𝒞′) ≤ C/d², over a random
  reverse-lexicographic point of a random k-face.
- *Template′ (proved, as in §16).* (L_gen,k′) and (C_gen′,k) together give w₂ ≥ d²/C.
- *Reduction to visible structure (proved).*
  1. Theorem R_hyp holds verbatim with Q′ = {Ĝ^p ∉ 𝒞′}. The residual has the same normals inside U
     and the same λ^p, hence the same germ.
  2. Delete every null block, that is, every class of normals with common support and sign
     pattern whose merged vector vanishes. By Lemma NB this changes neither V, nor Q′ (since
     𝒞′ + 𝒩_U = 𝒞′), nor reflectedness. So assume every class is visible.
  3. Then Q′ forces a visible class inside U. Otherwise no normal lies in U, and the germ is linear.
  4. V depends only on the merged vectors of the signed traces on W′.
- So §17's reduction and §18's lemmas apply unchanged, with two readings:
  - "a normal inside U" means "a visible class inside U";
  - "a live trace" means "a trace with nonzero merged vector", which is how §18 already counted e.
- On the (L_gen) side, (L_gen,k′) ⇒ (L_gen,k), since W_k ⊆ span σ(𝒞′) + R1h. The two are
  equivalent if σ(𝒞′) ⊆ W_k. Whether that holds is open.

**What null blocks add to (L_gen).**
- *On a triple, a null block is a zero-shadow generalized star.*
  - With sign pattern (+, +, −) on (a, b, c), N = Σ a_v σ(⟨v, x − x_c1⟩) with v ∈ ℝ²_{>0} and
    Σ a_v v = 0.
  - For the pattern (+, −, −), use σ(t) = σ(−t) + t and Σ a_w w = 0 to flip every normal. The block
    is then centred at the singleton.
  - So the triple part of 𝒞′ is "one generalized star plus zero-shadow generalized stars at
    arbitrary centres".
- *Probes.*
  - Triple blocks are ray-null: their ray values vanish, so σ(H + N) has the ray values of σ(H).
  - Blocks of support ≥ 4 need not be. σ(1,3,−2,−2) + σ(3,1,−2,−2) − σ(4,4,−4,−4) takes the
    value 1 at 1_{13}.
  - At a face U′ the germ is σ(Ĥ + N_{U′}), so N is invisible only at faces that contain no block
    support.
  - Neither fact is needed. 𝒞′ contains the generalized stars, so Theorems N and N′ already rule
    out probe certificates for (L_gen,k′). (L_gen,k′) is a global statement, like (L_gen,k).
- *Monotonicity.* Lemma M holds for 𝒞′, with the same proof.
  - At p = 1_{[k]}, a block whose support contains the lower coordinate is locally 0, by Lemma NB
    with one level.
  - A star centred at the lower coordinate is affine near p. So its germ is linear plus null,
    which lies in 𝒞′.
  - Hence (L_gen,k′) ⇒ (L_gen,k+1′).
- *Braid model.* It has no null blocks, so Theorem L and the Main Theorem are unaffected.

**Hyperedge traces: Φ″ fails, and what replaces it (exact).**
- *Vector form of the charge rule.* Group normals by signed trace τ = (T⁺, T⁻) on W′, and let
  V_τ = Σ a_w w|_{W′} be the merged vector.
  - z ∈ T⁺ is charged V_τ(z) when low(T) ∈ T⁻.
  - z ∈ T⁻ is charged −V_τ(z) when low(T) ∈ T⁺.
  - This is §17's rule summed over the group, since a_w|w_z| equals a_w w_z on T⁺ and −a_w w_z on
    T⁻.
  - Equivalently, with §18's convention (z is valid iff β_z + charge(z) = 0),
    V ⟺ Σ_τ σ_τ V_τ + β = Σ_τ V_τ|_{T⁻}, where σ_τ = [low(T_τ) ∈ T_τ⁻].
  - Pair traces are the case |T| = 2 of §18. A two-way arc is V_τ with full support.
- *The switch.*
  - On {a, b, c}, take the visible class w₁ = (2, −1, −1), w₂ = (3, −2, −1), with coefficients −3
    and 2. Its merged vector is e_c − e_b.
  - Take r such classes on {a, b, c_j}, j ≤ r, with β ≡ 0.
  - For every j with a lowest in {a, b, c_j}, c_j is charged −1 and b is charged +1. The element a
    is never charged.
  - So the order is valid iff b < a, or every c_j < a. Hence

      φ = 1/2 + 1/((r+1)(r+2)).

  - Checked for r ≤ 5 from gradients and Lemma RL statuses, without using the charge rule. Two
    disjoint switches give the square, checked for r ≤ 2 (`merged/switch_check.py`).
- *Φ″ fails for 3-traces.* Take two switches, on {a₁, b₁, c_j} and on {a₂, b₂, c_j}, sharing the
  leaves c_j, with r ≥ 2.
  - K is connected, and min_h e(K − h) = r.
  - But φ ≥ P(b₁ < a₁, b₂ < a₂) = 1/4. The exact values are 7/15, 7/20 and 43/140 for r = 1, 2, 3
    (`fix_check.py`; the referee obtained the same numbers independently).
  - So Conjecture Φ″ of §17, with one exceptional vertex, is false once traces have size 3.
  - Pair traces are special. There LO₂ makes two in-hubs cost 1/r, while two switches cost only a
    constant.
  - The mechanism: once b < a, every condition through the pair {a, b} is met at once.
- *Why switches need not hurt (C_gen′).*
  - A class of support 3 lies inside U with probability ≤ (k/m)³, one factor of m below a pair.
  - A switch has codegree ≤ m. So p disjoint switches contribute O(p·2^{−p}/m²) to F.
  - *Heuristic.* For classes of support 3 alone, F ≲ (k/m)³·e₃·sup_U φ(Γ − U). So φ ≲ L·m/e₃
    would suffice: anti-concentration at the scale of the average degree, not of e₃.
- *The form to aim for.*
  - Φ_struct: if φ_β(K) = λ, then all but O(L^c/λ) visible traces meet some set H of O(L)
    vertices, where L = log(e/λ).
  - Switches show that |H| ≍ L can be needed. For pair traces |H| = 1 suffices (Φ‴_log).
  - A hub argument with O(L) hubs pays O(kL/m) for H ∩ U ≠ ∅.

**Status after §19.**
- Proved:
  - Lemma NB;
  - Theorem M, so (C_gen,k) with cheap meaning generalized star is false at flag points;
  - template′, and its reduction to visible structure;
  - the failure of Φ″ for 3-traces (switches).
- The general-first-layer program is now:
  - (L_gen,k′) for some k: global and open. It implies (L_gen,k), and is equivalent to it if
    σ(𝒞′) ⊆ W_k;
  - (C_gen′,k): the visible anti-concentration of §§17–18, open for hyperedge traces. Next comes
    Φ_struct for traces of size ≤ 3, then a hub argument with O(L) hubs.
- Every face-restriction route, whatever its random point, needs a cheap class that contains the
  null-block germs: either by fiat, as in 𝒞′, or because σ of them lies in W_k. So §16.6's global
  question must now be asked for 𝒞′, unless σ(𝒞′) ⊆ W_k.
- *(See §20: (C_gen′) is false at reverse-lex points as well. In the bounded-support model the
  corrected targets are (L_gen,k″) and (C_gen″,k) for the class 𝒞″. Without a bound on supports,
  reverse-lex points do not suffice.)*

**Independent check of §19 (2026-12-26).** A separate referee pass confirmed Lemma NB,
Theorem M, the reduction to visible structure, Lemma M for 𝒞′ and the switch value. It recomputed
the switch from G(p) = 0 at exact reverse-lex points, using neither Lemma RL nor the charge rule.

It found the following, all now fixed:
- "both signs ⇒ σ(Ĝ) ∉ R1h" was a non sequitur; step 4 replaces it;
- the 𝒞_max loophole, now stated under Consequences;
- the claim that (L_gen,k′) is stronger than (L_gen,k) was an overclaim; it is only known to
  imply it;
- a false "flag-null" claim for blocks of support ≥ 4;
- a sign error in the vector form;
- Φ″ is stated for connected K, so disjoint switches did not refute it; shared leaves now do;
- the slack bound is now labelled heuristic.

Its numerical checks:
- survival at 60 flag points for each of five (d, k) pairs;
- 20 000 middle-third tests;
- 3 024 witness points;
- 18 594 (instance, order) tests of the vector form;
- the continuous-point splits.

Scratch: `referee19/`.

## 20. Support objects: the exact free class at reverse-lex points, and (C_gen′) fails there too (2026-12-26)

§19 repaired (C_gen) by adding null blocks to the cheap class. At reverse-lex points that repair is
still too small: classes on one support with *different* sign patterns can cancel at every
reverse-lex point. This section:
- gives the validity condition for every neuron in terms of support objects;
- determines the exact free class of the reverse-lex model for bounded supports, and shows that
  for unbounded supports there is none short of everything (star sums);
- compares the other random points;
- restates the program, in the bounded-support model.

**Objects.** For a neuron G = Σ_w a_w σ(⟨w,·⟩) + ⟨λ,·⟩ and a set S, the *object on S* is the family
of normals with supp w = S. Put

  M^S_t = Σ_{supp w = S, w_t < 0} a_w w ∈ ℝ^S   (t ∈ S).

- Flipping a normal (σ(t) = σ(−t) + t) shifts every M^S_t by the same vector −a_w w and changes λ
  to match. So M^S modulo constants is intrinsic.
- In terms of the classes C on S (sign patterns π_C, merged vectors V_C), M^S_t = Σ_{C : π_C(t) = −}
  V_C. With one class per support, M^S_t = [π(t) = −]·V. Summed over the supports with a given
  trace, this is §19's vector form, and §17's charge rule is its scalar case.

**Proposition SO (reverse-lex validity for every neuron; proved).** At a reverse-lex flag point of
U, with W′ = E∖U,

  V ⟺ Σ_{S ⊄ U} M^S_{low(S∖U)}|_{W′} + λ|_{W′} = 0.

*Proof.* By Lemma RL, w is on iff w_{low(S∖U)} < 0. G vanishes near p in L_U iff the W′-part of its
gradient vanishes. G(p) = 0 then follows, since p ∈ L_U and the gradient is zero-sum. ∎
- Checked against direct gradients on 300 random neurons with supports 2–4 and up to four normals
  of arbitrary sign patterns per support: 0 mismatches (scratch `cyclic/cyclic_germ.py`).
- Group the objects by T = S∖U and put g_T(t) = Σ_{S∖U = T} M^S_t|_{W′}. Then
  V ⟺ Σ_{|T|≥2} g_T(low T) = b for a fixed b.

**Lemma LI (lowest elements are independent; proved).** Let 𝒯 be a family of distinct subsets of a
finite set W, each of size ≥ 2, and let g_T : T → ℝ^N. If Σ_T g_T(low T) is the same for every
order of W, then every g_T is constant.

*Proof.* Induction on |W|; the case |W| = 2 is clear.
- Fix a ∈ W and consider the orders with a lowest. Every T ∋ a has low T = a, so
  Σ_{T∌a} g_T(low T) is constant over the orders of W∖a.
- By induction g_T is constant for every T ∌ a, and every T ≠ W misses some a.
- If W ∈ 𝒯, then g_W(low W) is constant over orders, and low W takes every value. ∎

**Theorem F (the free class at reverse-lex points; proved).** Call an object *rev-lex-null* if
M^S_t ≡ c^S is constant, and put

  Ñ_S = Σ_{supp w = S} a_w σ(⟨w,·⟩) − ⟨c^S, ·⟩,

which does not depend on orientations. Suppose every support has size ≤ d − k. Then G vanishes near
every reverse-lex flag point of every k-face iff every object of G is rev-lex-null and
G = Σ_S Ñ_S.

*Proof.*
- (⇐) By Prop. SO the W′-gradient is Σ_{S⊄U} c^S|_{W′} − Σ_S c^S|_{W′} = −Σ_{S⊆U} c^S|_{W′} = 0.
- (⇒) Fix U. Objects with |S∖U| = 1 contribute constants. So by Prop. SO and Lemma LI, every g_T
  with |T| ≥ 2 is constant.
- Argue downward in |S|. Suppose every object on a support strictly containing S is rev-lex-null.
  Take U disjoint from S, which is possible since |S| ≤ d − k. On S,
  g_S = M^S + Σ_{S ⊊ S′ ⊆ S∪U} M^{S′}|_{W′}. The sum is constant on S, so M^S is constant.
- Finally, λ|_{W′} = −Σ_S c^S|_{W′} for every U forces λ = −Σ_S c^S. ∎

So, for neurons whose supports all have size ≤ d − k, the probability-one free class of the
reverse-lex model is exactly 𝒩″ = span{Ñ_S}.
- Take any cheap class that is permutation-invariant, is a finite union of linear subspaces, and
  misses some N ∈ 𝒩″_U. It admits a counterexample to (C) that survives with probability 1: sum
  the permuted copies of N with generic coefficients.
- The size hypothesis cannot be dropped: see the star sums below.
- On a 2-support, rev-lex-null objects are 0: the only partition is a|b, with M_a = V and M_b = 0.
- Null blocks are the rev-lex-null objects with one class (c = 0).
- *Dimension.*
  - An s-set has 2^{s−1} − 1 partitions. Each carries a merged vector in an (s−1)-dimensional
    space, and the normals of a fixed sign pattern span that space.
  - Constancy of M is s − 1 vector conditions. They are independent: the singleton partitions {t},
    t ≠ t₀, give an identity block.
  - So rev-lex-null objects modulo null blocks form a space of dimension (2^{s−1} − s)(s−1): 2, 12
    and 44 for s = 3, 4, 5, and 124 on all supports in ℝ⁵.
  - Exact ranks over all normals with entries ≤ 6 (s = 3) and ≤ 5 (s = 4) give 2 and 12
    (`cyclic/free_dims2.py`).

**Theorem M″ (cyclic triples; proved).** On S = {x, y, z}, take three classes with centres x, y, z,
each oriented with its centre positive and each with the same merged vector v ≠ 0. For example,
for (c, a, b) = (x, y, z), (y, z, x), (z, x, y), take

  f_c = α σ(2x_c − x_a − x_b) + β σ(3x_c − 2x_a − x_b),  β = v_b − v_a,  α = v_a − 2v_b.

Then:
- M^S ≡ 2v, since at any reverse-lex point exactly the two classes whose centre is not the lowest
  element are on. So the object is rev-lex-null, with Ñ_S = f_x + f_y + f_z − 2⟨v,·⟩.
- Ñ_S ∉ 𝒞′. Its sign-pattern groups have nonzero merged vectors at three different centres, while
  𝒞′ allows non-null groups at one centre only, and R1h representations are unique.
- G = Σ_T Ñ_T, over all triples T and with any v_T ≠ 0, vanishes near every reverse-lex flag point
  of every face. For k ≥ 3 its germ at every k-face U is exactly Σ_{T⊆U} Ñ_T, which is not in 𝒞′.

So (C_gen′,k) of §19 is false at reverse-lex points for every k ≥ 3.

Checks (exact rationals, scratch `cyclic/`):
- G with random integer v_T vanishes near all 160 reverse-lex flag points tried, with
  (d, k) = (6,4), (7,4), (7,5), (8,5). Each was tested at p and at four random nearby points of L_U
  (`cyclic_check.py`).
- σ(germ) has a hyperplane carrying a non-constant jump at 27 of 27 faces (d = 7, k = 4), so
  σ(germ) ∉ R1h (`cyclic_germ.py`).
- The same G vanishes near none of 160 lexicographic flag points. It vanishes near 21, 2, 13 and 5
  of 40 continuous points for the four (d, k). The reasons are given below.
- As in §19, a loophole remains: refuting the largest admissible class
  {H : σ(H) ∈ span σ(𝒞′) + R1h} would need σ(germ) outside that span, which is open.

**Star sums: unbounded supports defeat reverse-lex points (found by the referee; proved and
checked).** Theorem F needs every support to have size ≤ d − k. Without that hypothesis there is no
restriction on germs at all.
- *Construction.* Take G = Σ_{|S|≥2} Σ_{t∈S} β_{|S|} σ(x(S) − |S|·x_t) with λ = 0. This is a sum of
  generalized stars, one family per centre. Put α_s = −sβ_s. The object on S has
  M^S_t = α_s(e_t − 1_S/s).
- *Statuses.* At a reverse-lex point, the normal for (S, t) is on iff t = low(S∖U). Group by
  T = S∖U with |T| = m. Then g_T(low T) = Σ_{j=0}^{k} C(k,j)·α_{m+j}·(e_{low T} − 1_T/(m+j)).
- *Conditions.*
  - Impose Σ_j C(k,j) α_{m+j} = 0 for 2 ≤ m ≤ d − k. Then every g_T is a multiple of 1_T.
  - By symmetry, the W′-gradient is then a multiple of 1_{W′}, with a coefficient independent of
    U. One more linear condition makes it 0.
  - These are d − k conditions on α₂, …, α_d, leaving a solution space of dimension ≥ k − 1. It
    contains solutions with α₃ ≠ 0, checked for k = 3, …, 6 and d ≤ 40.
- *Consequence.* G vanishes near every reverse-lex flag point of every k-face. Every 3-object
  inside U has M_t − M_{t′} = α₃(e_t − e_{t′}) ≠ 0, so it is constant off no centre. By the centre
  condition below, Ĝ^p ∉ 𝒞″ at every face.
- *Integer example.* Take d = 6, k = 3, with coefficients (77, −54, 31, −8, −15) on
  σ(x(S) − |S|x_t) for |S| = 2, …, 6.
  - It vanishes near all 120 reverse-lex flag points. This was checked by the referee and again in
    `cyclic/starsum_verify.py`.
  - It vanishes near none of 60 lexicographic points. At tied flag points it vanishes exactly at
    the untied ones (120 of 480; §21).
- *Every germ is free.* With all supports allowed, every configuration of objects inside a fixed
  face, modulo rev-lex-null ones, extends to a neuron that vanishes near every reverse-lex flag
  point.
  - The referee's exact projection ranks are full: 7/7 for (d, k) = (6,3), (7,3), (8,3), and 31/31
    for (7,4), (8,4).
  - With supports ≤ d − k the rank is 0, as Theorem F says (scratch `referee20/`).
- So at reverse-lex points the template needs a bound on supports.
  - In the *bounded-support model*, where every support has size ≤ s₀, Theorem F applies at every
    level m ≥ s₀ + k of Theorem R_hyp's chain.
  - The levels below cost at most (s₀ + k)²/(n(n−1)), since F ≤ 1 there.
  - For unbounded supports, the reverse-lex route needs another idea.

**The other random points also have free objects outside 𝒞′ (checked).**
- *Lexicographic points.* Take generic normals, with no vanishing proper subset sums.
  - An object on S ⊆ W′ contributes P^S_{high(S)}, where P^S_t = Σ_{w_t>0} a_w w. An object with
    S ∩ U = A, a nonempty proper subset of S, contributes D⁺^S(A) = Σ_{w(A)>0} a_w w, which U fixes.
  - Let |S| ≤ min(k, d − k), so that every A occurs. Then an object is free by itself iff:
    - M^S is constant;
    - D⁺^S(A) = P^S on S∖A for every nonempty proper A;
    - its linear part is −c^S.
  - The linear part agrees automatically. Since D⁺^S(S∖t) = M^S_t, the condition at t gives
    (P^S)_t = (c^S)_t, so P^S = c^S.
  - Whether objects on different supports can cancel each other at lexicographic points is not
    settled here.
  - On 3-supports this leaves only null blocks. With centred classes of merged vector v,
    D⁺^S({x,y}) = 2v must equal v on z, so v = 0. This is why the cyclic-triple neuron fails at
    lexicographic points: its gradient is v or 2v according as |T ∩ U| ≤ 1 or = 2.
  - On 4-supports more survives. Over generic normals with entries ≤ 5:
    - there are 27 extra dimensions beyond the null blocks grouped by full subset-sum sign vector;
    - the free space has dimension 139, of which 130 dimensions lie in the sign-pattern null
      blocks of 𝒞′. So 9 dimensions lie outside them, and 9 dimensions of those null blocks are
      not lex-free. The numbers are the same at entries ≤ 6.
    - an explicit 10-normal object has non-null 2|2 groups, so it is outside 𝒞′ at every centre.
      Replicated over all 4-subsets of [7], it vanishes near 25/25 lexicographic and 25/25
      reverse-lex flag points (`lex_obj_check.py`).
  - Objects that are lex-free by themselves have M constant and linear part −c^S, so they lie in
    𝒩″.
    - On 3-supports they are exactly the null blocks.
    - On 4-supports they include objects outside 𝒞′, while some null blocks of 𝒞′ are not
      lex-free.
- *Continuous points.* A near-null cluster may mix sign patterns when it surrounds a lower-support
  direction. Example: w₁ = (1, −1+ε, −ε), w₂ = (1−ε, −1, ε), w₃ = (1, −1, 0) on (x, y, z), with
  coefficients 1, 1, −(2−ε).
  - Its merged vector is 0, and it is nonzero only in O(ε)-wedges. The exception is a face
    containing {x, y} but not z, where it splits with W′-gradient −ε·e_z.
  - The cluster mixes supports, {x, y} and {x, y, z}, as well as sign patterns.
  - Its germ at U ⊇ {x, y, z} has non-null groups at the centres x and y, so it is outside 𝒞′.
  - *Heuristic count, not a proof.* Take N clusters on distinct pairs.
    - For N ≤ c·m²/k², the survival probability is bounded below by a constant.
    - The germ is non-cheap with probability ≈ N(k/m)³.
    - For N ≍ m²/k² this suggests F ≍ k/m, so that at continuous points the cheap class 𝒞′
      would give no superlinear bound.
  - Checked with 30 clusters in d = 24, ε = 10⁻⁶ (`cluster_sparse.py`). Survival was 83/150 for
    random U, against P(no cluster pair inside U) ≈ 0.50, and 88/150 given a cluster triple
    inside U. The referee's rerun gave 80/150 and 97/150. One simulation at one size cannot show a
    scaling.
  - The cyclic triple itself fails at continuous points: Ñ_T is a nonzero CPWL function of x_T,
    so it is nonzero on an open cone.
  - This sharpens the continuous-point remark of §19.
- *The trade-off.*
  - Theorem R_hyp needs statuses that are decided by the lowest element: that is what makes the
    top-down reading causal.
  - With that rule, Prop. SO makes every rev-lex-null object free. Lemma LI shows that, for
    supports ≤ d − k, nothing else is.
  - So in the bounded-support model the reverse-lex route needs (L) for 𝒞″, not for 𝒞′, up to
    the loophole 𝒞_max noted above.
  - The other two models have no proved chain rule:
    - at lexicographic points the free objects are not inside 𝒞′;
    - at continuous points there is no probability-one free class, and the high-probability
      survivors are not inside 𝒞′.

**The program at reverse-lex points, corrected.**
- 𝒞″_U = {H + N : H a generalized star or a linear function on ℝ^U, N ∈ 𝒩″_U}, where 𝒩″_U is
  spanned by the Ñ_S with S ⊆ U.
- *Centre condition (proved).* Write Ĝ^p = Σ_{S⊆U} obj_S + ⟨μ,·⟩ on ℝ^U. Then Ĝ^p ∈ 𝒞″_U iff one of
  the following holds:
  - every object inside U is rev-lex-null;
  - there is c ∈ U such that every object inside U has M^S constant on S∖c, with value m^S say,
    and μ + Σ_{S⊆U} m^S = 0.

  *Proof.*
  - A c-star class, in its own orientation (c negative), has M_t = [t = c]V*.
  - An object that is constant off c therefore splits as a rev-lex-null object, plus a c-star
    class with merged vector M_c − m^S, plus ⟨m^S,·⟩. Any zero-sum vector is the merged vector of
    a class with any prescribed partition.
  - A generalized star has no linear part, so the remainder μ + Σ m^S must vanish.
  - For the converse: μ + Σ_S m^S is invariant under flips and vanishes on generalized stars and
    on 𝒩″. Uniqueness of R1h representations then gives it. ∎
  - In the braid model this is §12's condition: the edges inside U all at one centre b, and every
    κ_x = 0.
  - As before, Q″ needs an object inside U that is not rev-lex-null. A configuration with a single centre is
    non-cheap only through the linear remainder, that is, through defects.
- (L_gen,k″): max_k ∉ span{σ(H) : H ∈ 𝒞″_k} + R1h(ℝ^k).
  - It implies (L_gen,k′).
  - It is open, and global by Theorem N.
- (C_gen″,k): in the bounded-support model, P(V and Ĝ^p ∉ 𝒞″) ≤ C/d², at a random reverse-lex
  point of a random k-face. Without a bound on supports it is false, by the star sums.
- *Template″ and Lemma M″ (proved).*
  - (L_gen,k″) and (C_gen″,k) give w₂ ≥ d²/C, as in §16, for networks whose first-layer normals
    have supports of size ≤ s₀.
  - At p = 1_{[k]}, objects through the lower coordinate are linear, by the reverse-lex rule with
    that coordinate lowest. So (L_gen,k″) ⇒ (L_gen,k+1″).
- *Reduction (proved).*
  - Ñ_S vanishes near every reverse-lex point of every face not containing S. It contributes 0 to
    every D(P_s) of Theorem R_hyp, since M^S_{low}(P_s) = c^S(P_s).
  - So reducing each object modulo 𝒩″_S changes neither V, nor the blocked sets, nor Q″ (since
    𝒞″ + 𝒩″ = 𝒞″).
  - Theorem R_hyp holds with Q″.
  - In the bounded-support model, Theorem F shows that Q″ is incompatible with every g_T being
    constant.
  - So (C_gen″) is the following anti-concentration problem on reflected neurons:
    P(Σ_T g_T(low T) = b) is small for families of g_T that are not all constant, against the
    probability of Q″.
- §18 is unaffected: its lemmas are about arbitrary pair graphs. §19's switch is a
  one-class object, so Φ″ still fails for 3-objects and the target remains a structure statement.

**Lemma CI (conditional independence; proved).** Fix U and the restricted objects g_T. Let B ⊆ W′
meet every T with non-constant g_T in at most one element, and condition on the labels outside B.
Then

  Σ_T g_T(low T) = const + Σ_{z∈B} Y_z(λ_z),   Y_z(s) = Σ_{T∋z} [s < θ_T]·(g_T(z) − g_T(m_T)),

where θ_T is the least label on T∖z and m_T is its element. The Y_z are independent.

*Projected form.* For a set I of coordinates, the same holds for the projections (g_T)_I, with B
required to meet only those T whose projection is non-constant. Since V implies the projected
equation, the bounds below hold with projections. Hence:
1. φ ≤ E[min(1, C_KR·(Σ_{z∈B}(1 − Q(Y_z)))^{−1/2})].
   - Here Q(Y) is the largest atom of Y and C_KR is absolute.
   - This is the Kolmogorov–Rogozin inequality applied to ⟨θ, Y_z⟩ for a generic θ, with
     interval length below every atom spacing.
2. If each Y_z has a private coordinate i_z, one used by no other Y_{z′}, then
   φ ≤ E[Π_z Q((Y_z)_{i_z})].
3. 1 − Q(Y_z) ≥ min(ℓ⁻, ℓ⁺) whenever some x has nonzero jump J_x = Σ_{T : m_T = x}(g_T(z) − g_T(x)),
   where ℓ^∓ are the gaps of labels just below and just above λ_x.

What it covers:
- LO₁ and the in-star are case 1, with B the in-neighbours.
  - On a general graph, LO₁ needs the projected form with I = {z}, since N⁻(z) may contain arcs.
- Lemma E is case 2, up to constants. The largest-atom bound gives 3/4 per vertex, not 2/3.
- Out-hubs and the switch are case 2, with B the leaves.
  - Given the hub labels, the leaves are independent.
  - The switch's leaves are degenerate exactly when b < a.
- So Lemma CI covers these tools for objects of every size. Lemma W, LO₂, LO_t and Theorem Φ‴_log
  are not instances of it.
- It does not supply the structural step: once the hubs are fixed, finding a large B whose Y_z are
  non-degenerate.

**Status after §20.**
- Proved:
  - Prop. SO and Lemma LI;
  - Theorem F, the exact free class at reverse-lex points for supports ≤ d − k;
  - the star sums: without a bound on supports, (C_gen″,k) is false;
  - Theorem M″ (cyclic triples), so (C_gen′) is false at reverse-lex points;
  - the centre condition;
  - template″ and Lemma M″;
  - the reduction of (C_gen″) to object anti-concentration on reflected neurons;
  - Lemma CI.
- Exact checks: lexicographic points have free 4-objects outside 𝒞′.
- Heuristic: at continuous points, mixed near-null clusters suggest F ≍ k/m against 𝒞′.
- The program at reverse-lex points, in the bounded-support model:
  - (L_gen,k″): global and open;
  - (C_gen″,k): object anti-concentration, open beyond pairs.
- For unbounded supports, reverse-lex points restrict germs not at all.
- For bounded supports, the decisive question is now whether σ(𝒞″) can form max_k. Relative to 𝒞′, 𝒞″ adds
  (2^{s−1} − s)(s−1) dimensions per s-support, 124 in ℝ⁵.

**Independent check of §20 (2026-12-26).** A referee re-derived §20 with its own exact code
(scratch `referee20/`).
- Confirmed:
  - Prop. SO: 400 random neurons with supports 2–5, 0 mismatches;
  - Lemma LI;
  - Theorem F under its size hypothesis, including the dimension of the vanishing space;
  - the dimension formula, with 124 in ℝ⁵;
  - Theorem M″: 240/240 reverse-lex and 0/240 lexicographic points, and germ = Σ Ñ_T;
  - the lexicographic 4-support numbers;
  - the 10-normal object;
  - the centre condition, template″, Lemma M″, and Lemma CI items 1–3.
- Found:
  - the star sums: (C_gen″,k) is false without a bound on supports;
  - the overclaim "any smaller cheap class";
  - the misplacement of the lexicographic free class, and the missing linear-part step;
  - the basis-dependent count;
  - an overclaimed scaling for continuous clusters;
  - the misattributed role of Lemma LI;
  - Lemma CI: a missing projected form, an uncited out-hub bound, and the overclaim "unifies";
  - stale pointers in §§16–19.
- All are fixed above.

Scratch: `cyclic/`, `referee20/`.

## 21. Tied flag points: a smaller causal free class, and what ties cost (2026-12-26)

§20 found that reverse-lex points make every rev-lex-null object free, cyclic triples included.
The cause is that a status is decided by one element. This section lets every level of the flag
below U hold several elements (a *block*), so that a status is decided by a *sum*. That keeps
causality block by block and shrinks the free class, for supports ≤ d − k, to the *subset-null*
objects. These are also the objects that are free by themselves at lexicographic points (generic
normals; Prop. SN.1). There are two prices:
- a rate condition on ties, which §12's counting does not yet handle;
- for unbounded supports, ties do not help: once non-generic normals are allowed, every germ tested
  is free, as at reverse-lex points (found by the referee; checked).

**Tied flag points.** A *tied flag* of U is an ordered partition of W = [n]∖U into blocks
B₀ (just below U), B₁, …, together with an internal order in each block. Put F_j = U ∪ B₀ ∪ ⋯ ∪ B_{j−1}
and

  p = Σ_j t_j 1_{F_j} + Σ_b δ_b η^{(b)},   t_{b−1} ≪ δ_b ≪ t_b,

where η^{(b)} is a reverse-lex flag point of the internal order of B_b, supported on B_b. The gap
above block b is t_b, so the spread inside a block is smaller than the gap above it and larger
than the gap above that.

**Lemma RL_t (status rule; proved).** Let w be a zero-sum normal with supp w = S ⊄ U. Let B be the
lowest block meeting S, and A = S ∩ B. Then w is on at p iff
- w(A) < 0, or
- w(A) = 0 and w_a < 0, where a is the internally lowest element of A.

*Proof.* Let B = B_b. Then w(F_j) = 0 for j > b and w(F_b) = −w(A), so the leading term of ⟨w,p⟩
is −t_b w(A). If w(A) = 0, the next term is δ_b⟨w_A, η^{(b)}⟩: every other term is O(t_{b−1}) or
O(δ_{b′}) with b′ < b. By Lemma RL inside B (w_A is zero-sum and nonzero), it has the sign of
−w_a. ∎
- Checked against exact difference quotients for 200 random neurons with supports 2–4, including
  degenerate normals with w(A) = 0: 0 mismatches in 792 gradient coordinates (scratch
  `cyclic/tied_check.py`). That script uses a generic internal point η, with status ⟨w_A, η⟩ > 0,
  not the reverse-lex internal rule. The referee checked the stated rule with a genuine internal
  reverse-lex point: 0 mismatches in 28218 normals, 3308 of them with w(A) = 0
  (`referee21/rl_t_check.py`).
- *Causality.* The status of w is decided by its lowest block. So the top-down reading of
  Theorem R_hyp is causal block by block: the blocks are revealed from the bottom, and removing a
  block decides the normals whose lowest block it is. It is not causal element by element:
  revealing y before x cannot decide a normal whose status depends on w_x + w_y. Prop. T needs
  element-by-element causality, so it does not transfer as it stands (route (B) below).
- *Braid normals.* For e_a − e_b the rule reduces to the order of a and b in the refined order.
  Suppose the refined order is uniform and independent of the cut into blocks. Then every braid
  neuron has the same statuses, the same V and the same germ as in the braid model. So all
  braid-model results (§§12–15) hold verbatim at tied flag points.

**Validity.** Put D^S(A) = Σ_{supp w = S, w on at A} a_w w. This is defined for every nonempty
A ⊆ S, refined by the internal order when some normals have w(A) = 0. Then

  V ⟺ Σ_{S⊄U} D^S(A_S)|_{W′} + λ|_{W′} = 0,   A_S = S ∩ (lowest block meeting S∖U).

**Lemma LI_t (proved).** Let 𝒯 be a family of distinct subsets of a finite set W, each of size
≥ 2, with functions g_T(A) of the nonempty A ⊆ T (and of the internal order of A). If
Σ_T g_T(A_T) is the same for every tied flag of W, then every g_T is constant.

*Proof.* This is Lemma LI's proof with "a lowest" read as "{a} is the lowest block". In the step
for T = W, the lowest block can be any nonempty subset of W. ∎

**Theorem F_t (the free class at tied flag points; proved).** Call an object on S *subset-null* if
D^S(A) = c^S is the same vector for every nonempty proper A ⊆ S, refined statuses included. Let
every support have size ≤ d − k. Then G vanishes near every tied flag point of every k-face iff every object is subset-null and
G = Σ_S Ñ_S, where Ñ_S = Σ_{supp w=S} a_w σ(⟨w,·⟩) − ⟨c^S,·⟩.

*Proof.* As for Theorem F, with Lemma LI_t in place of Lemma LI. Take U disjoint from S. An object
on S′ ⊋ S with S′∖U = S has A_{S′} = A_S, so by induction it contributes the constant c^{S′}.
When all of S lies in one block, w(S) = 0 for every normal, and the internal rule gives M^S_{low}.
That condition is implied by the singletons. ∎
- The statement is deterministic. For the probability-one reading, let every tied flag occur with
  positive probability.

*Geometric form (generic normals).* Let N_S = Σ a_w σ(⟨w,·⟩). The gradient of N_S near the cube
vertex −1_A (mod the diagonal) is D^S(A), and near +1_A it is D^S(S∖A). (A normal with w(A) = 0
has −1_A on its hyperplane, so for it the refined status replaces the gradient.)
- Rev-lex-null (§20): ∇N_S is constant near the s points −e_t.
- Subset-null: ∇N_S is constant near all 2^s − 2 nonconstant cube vertices ±1_A.

**Proposition SN (structure of subset-null objects).**
1. *Subset-null = free by itself at lexicographic points* (proved, per support, for generic
   normals and |S| ≤ min(k + 1, d − k), so that every A occurs). Cross-support cancellation at
   lexicographic points is not settled (§20).
   - At lex points an object inside W′ contributes P^S_{high} = V^S − M^S_{high}. An object
     meeting U in A contributes Σ_{w(A)>0} a_w w = V^S − D^S(A).
   - So it is free by itself iff M^S ≡ c and D^S(A) = c on S∖A for every proper A.
   - Apply the second condition to A and to S∖A. On A it gives D^S(A) = V − c. Summing all
     coordinates of D^S(A) then gives (V − 2c)(A) = 0. This holds for every A, so V = 2c, and
     hence D^S(A) = c.
   - The converse is immediate.
   - So the objects that are lex-free by themselves lie in 𝒩″, and on 3-supports they are exactly
     the null blocks. On 4-supports they neither contain nor are contained in the sign-pattern
     null blocks, as §20 records: some of those that cross resonance chambers are not free. At
     s = 4, sign-pattern null blocks span 27 dimensions modulo chamber-consistent ones, 18 of
     them subset-null and 9 not (referee).
2. *Pattern level* (necessity proved; sufficiency checked for s ≤ 5).
   - Subset-null forces M^S ≡ c and V^S = 2c, that is, P^S ≡ M^S: the gradients near +e_t and −e_t
     agree.
   - For the merged vectors y_P of the sign patterns, this is one vector condition beyond
     rev-lex-null.
   - Conversely, every pattern-level configuration with M ≡ c and V = 2c refines to a
     subset-null object. This was checked from all resonance chambers for s = 3, 4, 5.
   - The scalar dimensions modulo sign-pattern null blocks are 2^{s−1} − s − 1 = 0, 3, 10. Those of
     rev-lex-null objects are 2^{s−1} − s = 1, 4, 11. Multiply by s − 1 for objects.
   - Per support, subset-null objects and sign-pattern null blocks have the same dimension (scalar
     0/0, 9/9, 170/170 for s = 3, 4, 5, with intersections 0, 6, 160; generic normals;
     `cyclic/tied_free.py`, confirmed by the referee). So each class has 0, 9 and 40 dimensions
     outside the other: for s ≥ 4 the two classes are incomparable. Beyond their intersection with
     null blocks, subset-null objects give 85 dimensions in ℝ⁵, against 124 for rev-lex-null
     objects.
3. *Three-supports.* Subset-null objects on 3-supports are exactly the null blocks, because there
   the sign patterns are the resonance chambers. A cyclic triple has M ≡ 2v but V = 3v, so it
   violates V = 2c. On any 3-support, D({a,b}) = P_c, since w({a,b}) = −w_c. So at a tied point
   where the lowest part of T (T = S∖U, as in §20) is a tied pair {a,b}, a cyclic triple
   contributes P_c = v instead of M = 2v.

Checks (exact, `cyclic/tied_check.py`, `cyclic/tied_free.py`):
- The cyclic-triple neuron of Theorem M″, at tied points with blocks of size ≤ 2, vanishes
  exactly when no triple has a tied pair as its lowest part: the prediction agrees at 120/120
  points.
- The 10-normal subset-null 4-object of §20, replicated over the 4-subsets of [7], vanishes near
  30/30 tied points with blocks of size ≤ 3.
- A chamber-consistent null block vanishes near 30/30 tied points. A sign-pattern null block that
  spreads over two resonance chambers vanishes near 8/30.

**What ties cost: a rate condition (proved).** Tied points kill rev-lex-null objects only through
ties, and a fixed pair is rarely tied. Let ρ be the largest probability that two given elements
of W share a block. The tie law is drawn given U and is exchangeable on W, and ρ bounds the
conditional pair-tie probability given U.

*Proposition (sparse cyclic configurations).* Let X ⊆ [n] with |X| = x. Let G = Σ_{T⊆X} Ñ_T be
the cyclic-triple neuron on the triples of X, with every v_T ≠ 0. Then at random tied flag points
of random k-faces,

  F(G) ≥ P(|U ∩ X| ≥ 3) · (1 − x²ρ),

with the germ outside 𝒮_U (defined below), and indeed outside any class whose objects on
3-supports are generalized-star classes and null blocks. In particular, for k ≥ 3 and
x = ⌊(2ρ)^{−1/2}⌋ with 3 ≤ x ≤ n/k, F(G) ≥ c·k³ n^{−3} ρ^{−3/2}.

*Proof.*
- Q holds when some triple of X lies in U. Then the germ contains Ñ_T, whose non-null groups have
  three different centres. A generalized star can absorb at most one of them, and the remaining
  objects of a cheap germ on 3-supports are null blocks. By uniqueness of R1h representations,
  the germ is not cheap.
- If no block contains two elements of X∖U, every triple T meeting W′ in at least two elements has
  a singleton lowest part, and so contributes 2v_T, as at reverse-lex points. Hence V holds.
- Q holds on {|U ∩ X| ≥ 3} whether or not V holds, since the objects inside U are fixed.
- By the union bound, P(some block contains two elements of X∖U | U) ≤ C(x,2)ρ ≤ x²ρ. ∎

Consequences:
- If the blocks are cut from a uniform order with each gap tied independently with probability
  q < 1, then ρ ≤ 2q/((1 − q)(n − k − 1)). Taking x ≍ √n gives F ≳ c(q) k³ n^{−3/2} (for k ≤ √n).
  So with bounded ties, (C) can hold at best at rate n^{−3/2} for the subset-null cheap class: the
  free class shrinks, but sparse cyclic configurations remain *nearly* free.
- (C) at rate n^{−2} with the cheap class 𝒮 below therefore needs ρ ≥ c(k, C)·n^{−2/3}. For an
  exchangeable law this implies in particular E Σ_b |B_b|² ≳ n^{4/3}. Examples are blocks of size
  ≍ n^{1/3}, or a single block of size n^{2/3}.
- *Higher-order analogues (referee; same proof).* On a (2j−1)-support take the self-dual family
  D(A) = c + [|A| ≥ j]·y with y ≠ 0. It is rev-lex-null but not subset-null, is outside 𝒮 for
  every centre, and is killed only by a block that holds at least j elements of X∖U. Sparse
  configurations of such objects force ρ_j ≳ n^{−(j−1)+1/(2j−1)}, where ρ_j is the probability
  that j given elements share a block (ρ₃ ≳ n^{−9/5}). Uniform blocks of size n^β need
  β ≥ 1/((j−1)(2j−1)), which binds at j = 2; both examples above satisfy every such condition.
  (Realizability of the family is covered by the span result below for 2j − 1 ≤ 7.)
- Braid neurons are unaffected by any of this. The obstruction found here involves only objects
  that are rev-lex-null but not subset-null. Rates for other non-free neurons at tied points have
  not been analysed, and Theorem R with blocks is open.
- At reverse-lex points (ρ = 0), the cyclic neuron on all triples has F = P(some triple in U) = 1
  for k ≥ 3 unless the cheap class contains Ñ_T. That is §20.

**Unbounded supports at tied points (ranks; mod p except at (6,3)).** Theorem F_t needs supports
≤ d − k, as Theorem F does.
- The star sums of §20 survive exactly at the untied (reverse-lex) flags; any tie kills them. With
  (d, k) = (6, 3) the integer example survives at 120 of all 480 tied flags, exactly the untied
  ones (referee, enumerating every flag; the earlier "8 of 60" was a random sample, and 1/9 of
  those flags were untied).
  - The reason is that a tie changes the statuses of the star normals whose support meets the
    lowest block of T = S∖U in two or more elements. (An earlier one-line formula here was
    incomplete: when the lowest part is all of T, the lift S = T uses the internal rule and
    contributes α_m(e_a − 1_T/m) − mγ_m 1_T, with a the internally lowest element. The corrected
    formula matches the gradient at 480/480 flags; referee.)
- Large supports compensate for germs. The question is which configurations of objects inside a
  fixed face extend to a neuron that vanishes near every tied flag point.
  - It was computed with the families (D^S(A))_A as variables, which is exact by Lemma LI_t.
  - *Generic normals* (no vanishing proper subset sum) realize exactly the self-dual families,
    D(A) + D(S∖A) = V: the chamber indicators span the self-dual functions for s ≤ 7. Their
    dimension is 2^{s−1}(s−1) = 2, 8, 24, 64, 160 for s = 2, …, 6.
  - *Non-generic normals* (some w(A) = 0) have order-dependent refined statuses and realize
    strictly more families: span{st_w ⊗ w} has dimension 2, 8, 36, 184, 660 for s = 2, …, 6
    (referee; stable as the entry bound grows).
  - Ranks were taken mod p = 2³¹ − 1 (`cyclic/tied_freeall2.py`, `referee21/nongeneric.py`). At
    (6, 3) they agree with exact integer ranks.
  - The results, counted modulo subset-null objects:

  | (d, k) | supports | tied, generic normals | tied, all normals | reverse-lex | rev-lex-null mod subset-null |
  |---|---|---|---|---|---|
  | (5, 2) | all | 0 of 1 | 1 of 1 | | 0 |
  | (6, 2) | all | 0 of 1 | 1 of 1 | | 0 |
  | (7, 2) | all | 0 of 1 | | | 0 |
  | (5, 3) | all | 6 of 9 | 9 of 9 | | 2 |
  | (6, 3) | ≤ 3 | 0 of 9 | | | 2 |
  | (6, 3) | all | 2 of 9 | 9 of 9 | 9 of 9 | 2 |
  | (7, 3) | all | 2 of 9 | | | 2 |
  | (7, 4) | ≤ 3 | 0 of 30 | | | 8 |
  | (7, 4) | all | 29 of 51 | | | 20 |

- With generic normals the free part at (6, 3) and (7, 3) is exactly the cyclic direction on the
  3-support inside U (M ≡ 0, V ≠ 0); at (7, 4) it exceeds even the rev-lex-null objects.
- With all normals it is full at (5, 2), (6, 2), (5, 3) and (6, 3).
  - *Explicit witness (referee; re-verified).* The braid triangle σ(x₀−x₁) + σ(x₁−x₂) + σ(x₂−x₀)
    inside U₀ = {0, 1, 2} is outside 𝒞′, 𝒞″ and 𝒮: no centre covers all three edges, and
    2-supports carry no null blocks and no rev-lex-null objects. Over ℚ it extends to a neuron on
    ℝ⁶ with 475 normals, supports ≤ 5, 276 of them non-generic, that vanishes near all 480 tied
    flag points of all 3-faces. I re-checked this with my own construction of the tied points
    (two scale ratios, 10⁴ and 10⁶, exact integers): 480/480, and no ⟨w, p⟩ = 0 (scratch
    `check21/my_verify.py`). At (5, 2) a single σ(x₀−x₁) extends the same way (240/240; referee).
  - Summing permuted copies with generic coefficients, as in §20, then gives survival with
    probability 1 and a non-cheap germ at every face.
- So without a support bound, tied points restrict germs no more than reverse-lex points do, in
  every case computed. Both routes below are stated in the bounded-support model (supports ≤ s₀).
  In route (A) the levels m < s₀ + k cost at most (s₀ + k)²/(n(n−1)), as in §20. Route (B) needs
  Theorem R for blocks first.

**The two routes (bounded-support model).**
- *(A) Reverse-lex points, cheap class 𝒞″* (§20). Theorem R_hyp holds as proved. Needed:
  (L_gen,k″), and (C_gen″) as object anti-concentration.
- *(B) Heavily tied flag points, cheap class 𝒮_U* = {H + N : H a generalized star or linear,
  N a sum of subset-null objects inside U}.
  - 𝒮 ⊊ 𝒞″, so (L_gen,k^𝒮) is implied by (L_gen,k″). On objects with 3-supports, 𝒮 and 𝒞′
    agree. For s ≥ 4 they are incomparable (Prop. SN.2), and so are (L_gen,k^𝒮) and (L_gen,k′).
  - Braid results transfer verbatim (refined order uniform and independent of the cut), and the
    status rule is causal block by block.
  - Open: Theorem R with blocks of size ≍ n^{1/3}. §12's counting factors (1 − b/s) assume
    single-element levels. A block step needs a new notion of blocked set: removing a block can
    be valid when removing its elements one at a time is not. The residual at the first bad level
    must also have the model's law on m elements, so the tie law must be hereditary, for example
    with block sizes depending on depth.
  - Open: (C_gen^𝒮). The anti-concentration now comes from ties as well as from the order.
- Both routes end in a global question of the same kind:
  - (A) asks whether σ(generalized stars + rev-lex-null objects) can form max_k;
  - (B) asks the same for subset-null objects, which differ from sign-pattern null blocks by 0, 9
    and 40 dimensions in each direction on 3-, 4- and 5-supports.

**Status after §21.**
- Proved:
  - Lemma RL_t and Lemma LI_t;
  - Theorem F_t: the free class at tied flag points (supports ≤ d − k) is the subset-null class,
    which is also the class of objects free by themselves at lexicographic points (Prop. SN.1,
    generic normals);
  - the pattern-level necessary condition P ≡ M;
  - braid results transfer (refined order uniform and independent of the cut);
  - the rate proposition: (C) at rate n^{−2} needs ρ ≳ n^{−2/3}, and ρ_j ≳ n^{−(j−1)+1/(2j−1)}
    for j-fold ties.
- Checked:
  - pattern-level sufficiency for s ≤ 5;
  - the tied-point behaviour of cyclic triples, of subset-null objects and of null blocks;
  - with unbounded supports and non-generic normals, tied points leave every germ free at (5, 2),
    (6, 2), (5, 3) and (6, 3), with an exact witness (the braid triangle) at (6, 3). With generic
    normals only, the free part is the cyclic direction at (6, 3) and (7, 3), and 29/51 at (7, 4).
- Open:
  - route (A): (L_gen,k″) and (C_gen″);
  - route (B): (L_gen,k^𝒮), Theorem R for large blocks, and (C_gen^𝒮).

**Independent check of §21 (2026-12-26).** A referee re-derived §21 with its own code (scratch
`referee21/`).
- Confirmed: Lemma RL_t (0/28218, with the genuine internal rule), Lemma LI_t, Theorem F_t,
  Prop. SN (dimensions 0, 9, 40 and 85 vs 124; the span of chamber indicators for s = 3–7), the
  rate proposition, the cyclic-triple and 4-object checks, and every number of the generic-normal
  table, rebuilt by enumerating every tied flag.
- Found:
  - non-generic normals make every tested germ free at tied points with unbounded supports (the
    substantive finding; witness re-verified independently);
  - the overclaim "the lexicographic free class" (only free by itself, generic normals, all A
    occurring);
  - route (B) has no chain yet, so the low-level cost applies to route (A) only;
  - the star-sum formula was incomplete, and the star sum survives exactly at untied flags;
  - "those that cross resonance chambers are not free" (only 9 of 27 dimensions at s = 4);
  - subset-null objects and sign-pattern null blocks are incomparable for s ≥ 4;
  - the rate proposition's hypotheses and wording, plus higher-order tie analogues;
  - "the rate condition concerns only…" was heuristic;
  - the RL_t check used a generic internal point;
  - Theorem F_t's probability hypothesis, causality wording, and "exact ranks".
- All are fixed above.

Scratch: `cyclic/`, `referee21/`, `check21/`.

## 22. Defect data on 2-planes: certificates that see countably many planes fail (2026-12-26)

This section returns to (L_gen) of §16: max₅ ∉ W = span{σ(G) : G generalized star} + R1h. §16.2
and §16.5 ruled out four pure types of certificate. Here one invariant, the *defect data*, puts
every certificate into a normal form. A short argument then rules out every certificate that sees
only countably many 2-planes. This contains Prop. (codim 2) of §16.5 and its mixtures with point
masses and other finitely additive weights.

**Setting.** X = ℝ⁵/ℝ1 has dimension 4, and 𝓕 is the space of positively homogeneous CPWL functions
on X. For f ∈ 𝓕 and a hyperplane H, J_H(f) is the jump of the normal derivative of f across H. It
is a piecewise constant function on H and does not depend on the orientation of H.

**Definition (defect data).** Let P ⊂ X be a 2-plane and q ∈ P generic (off finitely many lines
of P, depending on f).
- Every kink hyperplane of f through q contains P. So near q, f is a linear term plus a function
  h_q of the transverse coordinate z ∈ X/P ≅ ℝ². h_q is homogeneous CPWL on ℝ², with kinks on
  finitely many half-lines.
- A hyperplane H ⊃ P is a line ℓ_H through 0 in X/P. Fix its two halves ℓ_H^± once and for all,
  and put D_{P,H}(f)(q) = j(ℓ_H⁺) − j(ℓ_H⁻), the difference of the jumps of h_q on the two halves.
- D_P(f)(q) = (D_{P,H}(f)(q))_{H⊃P}. A ReLU σ(⟨n,·⟩) has equal jumps on both halves of its line,
  so D_P(f)(q) is exactly the part of h_q that one-hidden-layer germs cannot produce.
- As q moves, D_P(f) is a step function on the circle P ∩ S. Its values lie in V_P, the space of
  finitely supported vectors indexed by the hyperplanes through P that satisfy the balancing
  condition of 2D germs: Σ_H D_{P,H} n_H = 0, where n_H is ℓ_H⁺ turned by a right angle.

**Facts.**
- (D1) *f ∈ R1h iff D_P(f) = 0 for every 2-plane P.*
  - ⇒: σ(⟨n,·⟩) has constant jump on its hyperplane.
  - ⇐: J_H(f) is piecewise constant on H. Its pieces are separated by 2-dimensional cones, each
    lying in a plane P ⊂ H, and the change across such a cone, at its generic points, is
    D_{P,H}(f). If all changes vanish, J_H(f) extends to a locally constant function on H minus
    the finitely many non-generic lines of these planes. A set of codimension 2 does not
    disconnect the 3-dimensional H, so J_H(f) is a constant c_H. (H minus finitely many 2-cones
    can be disconnected; it is the vanishing of the changes that removes the walls.) Then
    f − Σ_H c_H σ(⟨n_H,·⟩), with n_H unit normals, has no kinks, so it is linear. ∎
- (D2) *Polytopes.* Let Q be a polytope in the zero-sum hyperplane and f = h_Q. The germ at q is
  the support function of the face Q^q. It has a defect only if dim Q^q = 2 and P is the span of
  the normal cone of Q^q. Then D_P(h_Q)(q) lists the edge-length asymmetries ℓ(n) − ℓ(−n) of that
  polygon. Convexity gives c_H = J_H(h_Q) ≥ 0 in (D1). So (D1) for polytopes is the classical
  fact that a polytope whose 2-faces are all centrally symmetric is a zonotope.
- (D3) *max₅.* max₅ − mean = h_{Δ−c}, with c the centroid of the simplex Δ, and D ignores linear
  terms (so below we write D_P(max₅)). The 2-faces of the simplex are triangles. So D_P(max₅) = 0
  except on the ten planes P_abc = {x_a = x_b = x_c}. There D_{P_abc}(max₅) = D(max₃)·1_{τ_abc}.
  - τ_abc = {x_a = x_b = x_c ≥ x_d, x_f} is one of the four sectors of P_abc cut out by
    x_d = x_a and x_f = x_a. It is the union of two of the six braid arcs, and its angle in the
    quotient metric is arccos(−1/4) ≈ 104.5°.
  - D(max₃) has entries ±1 on H_ab, H_bc and H_ac, when the jump across H_ab is measured as the
    coefficient of σ(⟨e_a − e_b,·⟩). With unit normals the entries are ±√2. The signs depend on
    the choice of halves.
  - Checked exactly on all 25 braid planes (referee): no defects on the 15 planes of type (2,2,1),
    nor off τ.
- (D4) *Normal form of certificates.* f ↦ (D_P f)_P embeds 𝓕/R1h in the direct sum over all
  planes of the step functions on P ∩ S with values in V_P. A linear functional on 𝓕 that kills
  R1h therefore extends to the whole sum, so
    Λ(f) = Σ_P ⟨μ_P, D_P(f)⟩,
  where μ_P is a finitely additive, V_P*-valued set function on arcs of P ∩ S that vanishes on
  points. The sum is finite for each f. The extension uses the axiom of choice (a Hamel basis),
  and the normal form is not unique.
  - Λ is *supported on* a set 𝒫 of planes if Λ(f) depends only on (D_P f)_{P∈𝒫}. Equivalently,
    some normal form of Λ has μ_P = 0 for every P ∉ 𝒫.
  - Prop. (codim 2) of §16.5 is the case of countably many planes with μ_P given by densities. A
    functional of 2D germs that kills one-hidden-layer germs factors through D, by (D1) in
    dimension 2.
  - Atoms of μ_P are one-sided, δ_{ρ±} at a ray ρ, and see the one-sided values D_P(f)(ρ±); the
    jump of D_P across ρ is seen by δ_{ρ+} − δ_{ρ−}. This is germ data at ρ, but only along P.
  - Finite germ functionals (Theorem N), measures (N′) and hyperplane-jump integrals (Prop.
    (codim 1)) are in general not supported on countably many planes. They are the other pure
    types.
    - Witnesses (referee). A function pulled back from X/P₀ has defects only on P₀. So a
      functional supported on a countable 𝒫 vanishes on all such pullbacks for P₀ ∉ 𝒫.
    - Germ type: Σ_{x∈{u, v, −u−v}} [f′(p;x) − f′(p;−x)] kills R1h but is nonzero on suitable
      pullbacks, for an open set of planes P₀ ∋ p.
    - Measure type: a generic odd measure with zero first moment.
    - Codim-1 type: with ∫φ_H = 0, a pullback from P₀ ⊂ H has J_H = a, b on the two halves of H,
      so Λ = (a − b)∫_half φ_H, which is nonzero for generic P₀ ⊂ H.
- (D5) *Where a neuron can have defects.* Let G = Σ_k a_k σ(⟨w_k,·⟩), let P be a plane, and let
  q ∈ P be generic. By the Definition, ⟨w_k, q⟩ = 0 iff w_k ⊥ P, and G(q) ≠ 0 unless G ≡ 0 near q
  in P. Put B = {k : w_k ⊥ P} (balanced along P),
  A_q = {k : ⟨w_k,q⟩ > 0} (active) and ℓ_q = Σ_{k∈A_q} a_k w_k. Then D_P(σ(G))(q) ≠ 0 only if
  both of the following hold:
  - G ≡ 0 near q in P, that is, ℓ_q ⊥ P (otherwise σ(G) is G or 0 near q);
  - the germ σ(ℓ_q + Σ_{k∈B} a_k σ(⟨w_k,·⟩)) has a defect. It has none if B = ∅; if ℓ_q = 0 and
    the a_k with k ∈ B have one sign; or if B = {k} and ℓ_q ∈ ℝw_k (then the germ is a function
    of ⟨w_k,·⟩ alone).

  Consequence: a generalized star centred at e has defects only on planes with
  P^⊥ ∩ C_e ≠ {0}, where C_e = cone{e_c − e_e}, since its normals lie in C_e.
  - Call P *reachable from e* if P^⊥ ∩ C_e ≠ {0}, and *reachable* if it is reachable from some
    centre.
  - A braid plane is reachable from e iff the block of e has at least two elements. For example,
    P_abc is reachable from a, b and c but not from d.
  - An open set of planes is unreachable, since each C_e ∩ S is compact. A rational witness
    (referee): P = (span{u, v})^⊥ with u = (100, 31, −81, −81, 31) and
    v = (0, 95, 59, −59, −95). Every nonzero element of P^⊥ has at least two negative
    coordinates.

**Theorem B (proved).** Let 𝒫 be a countable set of 2-planes in X. There are ten
generalized-star neurons σ(G_abc), one for each triple abc, each centred in abc, with four inner
terms and first-layer normals of support ≤ 3, such that

  max₅ − Σ_abc σ(G_abc) has zero defect data on every plane of 𝒫.

Consequently, if a linear functional is supported on countably many planes and kills σ(G) for
every generalized star G, then it kills max₅. It kills R1h automatically, by (D1).

*Proof.*

*The test neuron.* Fix abc and a centre e ∈ abc. Write abc = {e,b,c}, let {d,f} be the
complement, y = x − x_e1 and n_i = e_i − e_e. For π = (α, α′, v_c, v_d, v′_c, v′_f) ∈ ℝ⁶_{>0} let

  G_π = σ(y_c) − σ(y_b) + α σ(v_c y_c + v_d y_d) + α′ σ(v′_c y_c + v′_f y_f).

This is a generalized star at e with normals n_c, n_b, w = v_c n_c + v_d n_d and
w′ = v′_c n_c + v′_f n_f. Only n_b has a negative coefficient.

*Braid planes.* A braid plane is a partition of [5] into three blocks. n_i ⊥ P iff i and e share
a block; w ⊥ P iff {c,d,e} is a block; w′ ⊥ P iff {c,f,e} is a block. Let q ∈ P be generic with
G_π ≡ 0 near q in P.
- Case ℓ_q = 0. By (D5), a defect needs n_b ∈ B together with a positive term in B.
  - n_b, n_c ∈ B forces the block {e,b,c}, so P = P_ebc.
  - n_b together with w (or w′) would need a block containing {b,c,d,e}, which no braid plane
    has.
  - On P_ebc, G_π = α σ(v_d y_d) + α′ σ(v′_f y_f). This vanishes exactly on τ_ebc, where the germ
    is σ(σ(z_c − z_e) − σ(z_b − z_e)) = max(z_e, z_b, z_c) − z_e − σ(z_b − z_e). Its defect is
    D(max₃).
- Case ℓ_q ≠ 0. Then Σ_{k∈A_q} a_k (w_k|_P) = 0. Also ⟨ℓ_q, q⟩ = G_π(q) = 0, and n_b is the only
  negative term, so n_b ∈ A_q.
  - If w or w′ is active, this is a nontrivial affine equation in (α, α′): an active w has
    w|_P ≠ 0, whatever v is.
  - There are finitely many such equations, one for each plane and each subset
    A ⊆ {n_c, n_b, w, w′}. Off their zero sets, A_q ⊆ {n_b, n_c}.
  - Then the sum vanishes only if A_q = {n_b, n_c} and n_c − n_b ⊥ P. So x_b = x_c > x_e on P
    near q.
  - Then n_b and n_c are active, not balanced, and w, w′ are not balanced either, since c and e
    lie in different blocks. So B = ∅ and there is no defect.

So for π off a proper algebraic subset, the only braid-plane defect data of σ(G_π) is
D(max₃)·1_{τ_ebc} on P_ebc.
- The case ℓ_q = 0 needs no genericity.
- The exceptional set is exactly {αv_d = 1} ∪ {α′v′_f = 1}. These add defects on P_{ec|bd} and
  P_{ec|bf}, respectively. The referee enumerated every plane and active set, with region
  feasibility (sympy), and confirmed this by exact defect computations.
- Other formal solutions are infeasible: there n_c is forced active together with n_b, or the
  solution needs negative parameters. Examples: α(v_c + v_d) = 1 on P_{bcd|e|f}, αv_c = 1 on
  P_{bc|de}, and α′v′_c = 1 on P_{bc|ef}.

*Non-braid planes.* Fix a non-braid plane P. If D_P(σ(G_π)) ≠ 0, then B ≠ ∅.
- w(π) ⊥ P is a proper algebraic condition on π: if it held for all π, then n_c, n_d ⊥ P, so
  P = P_cde. The same holds for w′.
- Otherwise B ⊆ {n_b, n_c}, and B is not both of them, since that gives P = P_ebc.
  - Say B = {n_b}. Then A_q ⊆ {n_c, w, w′}, all with positive coefficients. ⟨ℓ_q, q⟩ = 0 forces
    A_q = ∅, with no genericity needed. So ℓ_q = 0, and a single balanced term gives no defect.
  - Say B = {n_c}. Here genericity is really needed. Off a proper algebraic set (as above),
    A_q ⊆ {n_b}. Since n_b|_P ≠ 0 (else n_b ∈ B), A_q = ∅, and again there is no defect.
  - Example (referee, exact): P = {x_c = x_e, x_b − x_e = κ(x_d − x_e)}, with κ > 0 and κ ≠ 1,
    carries defects of σ(G_π) iff αv_d = κ.

So the bad set Z_P is contained in a proper algebraic subset of ℝ⁶_{>0}. (Z_P itself is only
semialgebraic.)

*Choice.*
- A countable union of proper algebraic subsets is Lebesgue-null. So π can avoid Z_P for every
  non-braid P ∈ 𝒫, and also the finitely many exceptional sets of the braid case.
- Do this for each triple independently.
- On P_abc the neurons contribute D(max₃)·1_{τ_abc}, the same as max₅ by (D3). On the other braid
  planes and on the non-braid planes of 𝒫, neither side has defects. ∎

**Check** (scratch `defect/braid_defect.py`, exact rationals). For one test neuron with
π = (3/2, 5/7, 2, 3, 1/3, 4/5), the defect data was computed from the exact transverse germ at
generic rational points of all 25 braid planes (about 1500 points per seed, three seeds).
- In every case it equals D(max₅) on τ₀₁₂ and is zero everywhere else.
- The script computes the germ exactly, but it extracts jumps by finite differences
  (ε = 10⁻¹²) and finds candidate lines by sampling 720 directions. The referee's symbolic code
  (scratch `referee22/`) agrees with it everywhere. It also confirmed that the full construction
  max₅ − Σ_abc σ(G_abc), with random centres and random π, has zero defect data at 750
  braid-plane points and on 6 non-braid planes.
- Integer parameters with a coincidence, αv_d = 1 or α′v′_f = 1 (the complete list), give extra
  defects on (2,2,1) planes. On P_{ec|bd} = {x_e = x_c, x_b = x_d}, −σ(y_b) and ασ(v_d y_d) cancel, because y_d = y_b there. The
  genericity clause is needed (`defect/degenerate.py`).

**What Theorem B says.**
- *The four pure types now ruled out:*
  - finite germ functionals (Theorem N);
  - measures (N′);
  - hyperplane-jump integrals over countably many hyperplanes (Prop. (codim 1));
  - defect functionals along countably many 2-planes, with arbitrary finitely additive weights
    (Theorem B, which contains Prop. (codim 2)), and their sums with finite germ functionals
    (Theorem BN below).
- *What a certificate must do.* No countable set of planes supports it: every normal form of a
  certificate has uncountably many nonzero μ_P. These include planes where max₅ has no defect.
  By (D5), only reachable planes matter. (Heuristically, the relevant planes move with the
  parameters of the neurons.)
- *Reformulation.* With F_π = Σ_abc σ(G_abc,π), (L_gen) ⟺ max₅ − F_π ∉ W, for every π, since
  F_π ∈ W.
  - For admissible π, max₅ − F_π has no defects on braid planes.
  - Its defects lie on finitely many non-braid reachable planes that depend on π. For generic π
    each test neuron has exactly 11 of them.
    - Write w = v_c y_c + v_d y_d and w′ = v′_c y_c + v′_f y_f for the inner forms, so the
      positive terms of G_π have forms y_c, w, w′ with coefficients 1, α, α′.
    - For each positive form w_k and each subset A′ of the other two, there is the plane
      {w_k = 0, y_b = Σ_{j∈A′} a_j w_j}. That gives 3 × 4 = 12 planes.
    - Exactly one of them is braid: P_ebc (k = y_c, A′ = ∅). It carries the τ_ebc defect.
    - The planes with A′ = ∅ come from two normals orthogonal to P with mixed signs; the others
      from the ℓ_q mechanism of (D5).
    - The plane {w = w′ = 0} has no defect, since both terms there are positive.
    - Exact check (scratch `chase/planes12.py`). A defect plane has P^⊥ spanned by two global
      kink normals of σ(G_π), so the script tests all 55 such planes for two generic π: exactly
      these 12 carry defects.
  - For any countable 𝒫 they can be made to avoid 𝒫.
- *Mixtures with germ functionals.* These are covered by Theorem BN below. The two arguments do not
  simply add. The germ of σ(G_π) at a fixed point need not converge to the germ of σ(g) as
  α, α′ → 0, where g = σ(y_c) − σ(y_b).
  - Take p with y_b = 0 > y_c and α σ(v_c y_c + v_d y_d) > 0. Then G_π(p) > 0, so the germ is that
    of G_π, which tends to −σ(z_b − z_e) plus a linear term. The germ of σ(g) is 0.
  - The referee checked exactly that this germ converges, but to the wrong limit.
- *Mixtures with measures (heuristic; not covered).* A measure is sup-norm continuous, and as
  α, α′ → 0, σ(G_π) → σ(g) uniformly. But the defect of σ(g) fills the whole circle P_ebc, not
  only τ_ebc, so the limit does not reproduce the test neuron's braid data.
- *The compact certificate of §16.1 cannot be repaired by a countable-plane term* (exact
  computation, scratch `skel/repair_probe.py`, `fullsupport_probe.py`).
  - On the test neurons, Λ_compact(σ(G_π)) = −1/2 for every π tried. This is consistent with a
    repair Λ_compact + Λ_B, which would then give Λ(max₅ − mean) = 1 + 5 = 6.
  - But Λ_compact is nonzero (values such as 2, 16/5 and 1/2) on 20 of 60 random generalized stars
    whose normals all have full support. Such stars have no braid-plane defects, since no
    full-support normal is orthogonal to a braid plane. For generic parameters they have none on
    any fixed countable set of planes. So Λ_B vanishes on them, and Λ_compact + Λ_B fails.
  - The general mixed case (finite germ functional plus countable-plane functional) is Theorem BN
    below.
- Like N and N′, Theorem B is a density statement. It does not decide (L_gen).

**Theorem BN (finite germs plus countably many planes; proved).** Let Λ = Λ_N + Λ_B, where Λ_N
is a finite germ functional (as in Theorem N) and Λ_B is supported on a countable set 𝒫 of
2-planes. If Λ kills R1h and σ(G) for every generalized star G, then Λ(max₅) = 0.

*Proof.* Enlarge 𝒫 to contain the 25 braid planes. Λ_B kills R1h by (D1), so Λ_N does too.
Write Λ_N = Σ_p Λ_p over pairwise non-proportional base points p ≠ 0. A germ at 0 is a value, and
a value is a germ at another point.

*Step 1 (structure of Λ_N).* Claim:
- Λ_p = 0 unless p ∈ ℝ_{>0}1_S with |S| ∈ {2, 3}.
- For |T| = 3, Λ_{1_T}(f) = Ψ_T(s_T f). Here s_T f(h) = f′(1_T; h) for h ∈ ℝ^T (zero off T), and
  Ψ_T is a finite combination of point values of functions on ℝ^T that kills linear functions.
- For S = {a, b}, Λ_{1_S}(f) = κ_S γ_S(f), where γ_S(f) = f′(1_S; e_a − e_b) + f′(1_S; e_b − e_a)
  and κ_S is a scalar.

To prove it, rerun the proof of Theorem N (§16.2) with three changes.
- (i) *Families.*
  - Theorem N uses, for one centre e, the stars G_a = ⟨a, φ⟩ with a ∈ ℝ^V. Here each step uses
    its own family V. Each V consists of rich generic full-support vectors plus at most one of the
    following special kinds. (Putting e_c with e_{c′}, or K with e_c, in one family would make
    |B| = 2 on a braid plane.)
    - nothing more;
    - generic vectors in the relative interior of the balanced cone {v ≥ 0 : ⟨v, y_p⟩ = 0}.
      These have full support when p has values on both sides of p_e;
    - generic support-3 vectors in S∖e, for dead points with Top = S, |S| = 4, and generic
      vectors on S^c∖e for live p = 1_S, |S| = 1, e ∉ S (also support 3);
    - the braid vector e_z, for live p = 1_T, |T| = 3, e ∉ T, with T^c = {e, z};
    - two generic vectors K supported on S^c∖e, for live p = 1_S with |S| = 2 and e ∉ S. This
      is the only *visible* family.
  - A full-support or support-3 vector has w_v orthogonal to no braid plane. For generic V and a
    fixed non-braid P ∈ 𝒫, no w_v is orthogonal to P. So B = {v : w_v ⊥ P} has |B| ≤ 1 for every
    P ∈ 𝒫, except B = K on P_{S^c} in the visible family. By (D5) there are two mechanisms.
    - A = ∅ with |B| = 2 (a mixed-sign face restriction). This occurs only in the visible family,
      on P_{S^c}, for every a.
    - ℓ_q ≠ 0. This confines a to the linear subspaces E_{P,A} below.
  - There the defect on P_{S^c} is D(σ(g₀(a_K))) on a sector σ_V ⊇ τ_{S^c} that depends only on
    V. Here K is the pair of vectors supported on S^c∖e.
  - In every other family, the a for which σ(G_a) is visible on some P ∈ 𝒫 form a countable union
    of linear subspaces Σ_{v∈A} a_v w_v|_P = 0, one for each P and each possible active set
    A ≠ ∅ (with |B| ≤ 1, A = ∅ gives no defect).
    - None of them contains a wall W_p, by the two-equation argument in (ii) below.
    - Λ_N(σ(G_a)) is piecewise linear on a finite fan. So it vanishes on every open cell and at
      generic points of every wall.
    - These are the only values the proof of Theorem N uses: crossing walls, (1) by continuity on
      W_p, and D ≡ 0 by continuity.
- (ii) *Crossing walls in the visible family.*
  - Here Λ_N(σ(G_a)) = −Λ_B(σ(G_a)) = −h(a_K) for generic a.
  - Theorem N crosses W_p = φ(p)^⊥ at a generic a₀. Cross instead along a direction δ with
    δ_K = 0 and ⟨δ, φ(p)⟩ ≠ 0. It exists because φ(p) ≠ 0 vanishes on K: those vectors are
    balanced at p = 1_S.
  - Choose a₀ generic in W_p.
    - Each extra defect condition (on a plane P ∈ 𝒫, with active set A ≠ ∅) consists of at most
      two linear equations in a. With only one, the condition forces ℓ_q = 0, which is harmless.
    - If both were multiples of the wall functional ⟨a, φ(p)⟩, then A = A_p and
      ⟨w_v, u − c(u)p⟩ = 0 for all v ∈ A_p and u ∈ P. The active w_v span X* (V is rich), so
      P ⊆ ℝp, which is absurd.
    - So a₀ lies on none of these subspaces. A generic line a₀ + ℝδ then meets their union in
      countably many points.
  - Along the line, Λ_N(σ(G_a)) = −h(a₀_K) off a countable set, and it is piecewise linear with
    finitely many pieces. So it is constant, also at s = 0. The remainder of Λ_N(σ(G_a)) − Λ_p(σ(G_a)) is
    linear near a₀. Λ_p is 0 on one side and ⟨a, U_p⟩ on the other.
  - Hence ⟨a₀, U_p⟩ = 0 and ⟨δ, U_p⟩ = 0. The a₀ range over a dense subset of W_p, so
    U_p ∈ ℝφ(p), and ⟨δ, φ(p)⟩ ≠ 0 gives U_p = 0. Then on the wall Λ_p(σ(G_{a₀})) equals
    the value on the zero side, which is 0. This is (1) of Theorem N.
- (iii) *Base points 1_T with |T| = 3.*
  - Theorem N uses centres e ∉ T (live) and e ∈ T (dead, whose face restrictions at T are
    visible on P_T). Use only e ∉ T.
  - The balanced vector there is e_z, z ∈ T^c∖e. Face restrictions with one term have no
    defect, so this family is invisible.
  - Steps 1–2 of Theorem N give ν̄_p ray-null outside A_T = {h constant on T^c}. So, by (F1),
    Λ_{1_T}(f) = Ψ̃(s_T f) + β f(1_T).
  - U_p = 0, applied to the inner ReLUs σ(⟨v, y⟩) with v ∈ V touching T (active; y_h = h on
    ℝ^T, since e ∉ T), gives Ψ̃(⟨v|_T, ·⟩) + β v(T) = 0. V contains at least three such vectors
    whose restrictions to T are independent.
  - So Ψ_T := Ψ̃ + β·(evaluation at 1_T) kills linear functions, and Λ_{1_T}(f) = Ψ_T(s_T f),
    since s_T f(1_T) = f(1_T).

The other base points are treated in this order.
- *p with ≥ 3 values.* The middle centre, with full-support balanced vectors (invisible), gives
  V_p^⊥ = 0 and then β_p = 0, as in Theorem N.
- *1_S with |S| = 1.* Live centres e ∉ S, with support-3 balanced vectors (invisible), give ν̄_p
  ray-null outside A_S/ℝp = 0. So Λ_p = β f(p), and U_p = 0 gives β = 0.
- *1_S with |S| = 4.* Dead centres e ∈ S, with support-3 vectors in S∖e (invisible, |B| = 0),
  give (2) for T = S. Dead points with |Top| ≤ 3 have φ′ = 0 in this family, so they do not
  interfere. Over all e ∈ S this gives ν̄_p ray-null. The live centre e ∉ S (V_p = ∅) gives
  β = 0.
- *1_S with |S| = 2, S = {a, b}.* Use live centres e ∉ S only, with the visible family and (ii).
  - Steps 1–2 of Theorem N give ν̄_p ray-null outside A_S/ℝp = ℝ(e_a − e_b). So
    Λ_p(f) = ν₊ f′(p; e_a − e_b) + ν₋ f′(p; e_b − e_a) + β f(p).
  - U_p = 0 on active inner ReLUs, as in (iii), gives ν₊(v_a − v_b) + ν₋(v_b − v_a) + β(v_a + v_b)
    = 0 for (v_a, v_b) spanning ℝ². So β = 0 and ν₊ = ν₋ = κ_S.
  - *Do not use dead centres e ∈ S here.* With {e_c} (S = {c, e}), the dead points 1_{ce},
    1_{cc′e} and 1_{cc′c″e} all have φ′ on the ray ℝ₊e_c. So (2) only gives
    κ_{ce} + Σ_{c′} Ψ_{cc′e}(σ(h_c − h_e)) = 0. Separating them, as Theorem N does, needs a vector
    on {c, c′}, which with e_c makes |B| = 2 on P_{ecc′} (the referee checked this defect).

*Step 2 (Ψ_T kills two-dimensional ReLUs).*
- Let u be zero-sum on T with all three entries nonzero. Take n = u + s(e_d − e_f), where
  T^c = {d, f} and s is generic. Then n is zero-sum and ⟨n, 1_{T′}⟩ ≠ 0 for the other nine
  triples: for T′ ⊇ {d, f} it is the entry u_c, and otherwise it involves ±s.
- Which two-valued rays is σ(⟨n,·⟩) balanced at? 1_T, and 1_{df} = −1_T (mod 1), where
  n_d + n_f = 0. Its other balanced points 1_S would need u_x + u_y = 0, n_x = 0 or u_x ± s = 0,
  which fail for generic s.
- Λ_N(σ(⟨n,·⟩)) = 0. At every unbalanced point the germ is linear or 0, and Ψ_{T′} and γ_S kill
  linear germs. So by Step 1

    0 = Ψ_T(σ(⟨u,·⟩)) + κ_{df} γ_{df}(σ(⟨n,·⟩)) = Ψ_T(σ(⟨u,·⟩)) + 2|s| κ_{df}.

- Two values of |s| give κ_{df} = 0 and Ψ_T(σ(⟨u,·⟩)) = 0. Every pair is the complement of a
  triple, so all κ_S = 0, and Λ_N = Σ_T Ψ_T(s_T ·).
- Ψ_T is a finite combination of point values, hence continuous in u. So this extends to every
  zero-sum u on T, including the braid normals e_a − e_b.

*Step 3 (conclusion).* Take Theorem B's ten neurons F_π for 𝒫. Since Λ(F_π) = 0 and
Λ_B(max₅ − F_π) = 0,

  Λ(max₅) = Λ_N(max₅ − F_π) = Σ_T Ψ_T(s_T(max₅ − F_π)).

- s_T max₅ = max_T: h ↦ max_{i∈T} h_i.
- For the neuron of T (centre e ∈ T, T = {e,b,c}), the completion terms are inactive at 1_T. So
  s_T σ(G_T) = σ(g_T) = max_T − h_e − σ(h_b − h_e).
- For the neuron of T′ ≠ T (centre e′, T′ = {e′,b′,c′}, complement {d′,f′}):
  - If e′ ∈ T, s_T of it is σ of its face restriction at T. On {e′,c′,d′} and {e′,c′,f′} that
    face restriction is σ(y_{c′}) plus one positive term; on {e′,b′,·} it is −σ(y_{b′}) alone; on
    {e′,d′,f′} it is empty. In every case σ of it is a sum of ReLUs or 0.
  - If e′ ∉ T, the terms balanced at 1_T have normals supported off T, which vanish on ℝ^T. So
    s_T of it is linear, a ReLU σ(ℓ) with ℓ(1_T) = 0, or 0.

So s_T(max₅ − F_π) is a linear function plus two-dimensional ReLUs, and Ψ_T kills it by Steps 1–2.
Hence Λ(max₅) = 0. ∎

**Independent check of Theorem BN (2026-12-26).** A referee checked the proof by hand and with
exact-rational code (scratch `refereeBN/`).
- Verdict: correct after fixes.
- The one gap: the first version used dead centres for |S| = 2. These merge 1_{ce} with the
  triple points (above), and Step 2 silently assumed Λ_{1_{df}} = 0. The live-centre form
  κ_S γ_S and the 2|s| term in Step 2 are the referee's repair, now in the text.
- Wording fixes, now in the text: separate families; the two defect mechanisms; "at most two"
  equations; density of a₀; three independent active vectors; Ψ_T as point values.
- Exact checks:
  - `slices.py`: 14,540 checks, 0 failures. They cover s_T max₅ = max_T; s_T σ(G_T) for every
    centre and labelling, with random π; and zero 2D defect of s_T σ(G_{T′}) for the other nine
    triples, including 63 balanced cases.
  - `sanity.py`: the defect test is not vacuous.
  - `remark.py`: the Remark with T = {0,1,2}, u = (2,−1,−1), v = (−1,3,−2).
    - Ψ_T kills R1h slices and 80 stars centred outside T.
    - D_{P_T}(σ(G)) = D(s_T σ(G)) on both sides of 1_T, for 60 stars centred in T.
    - Test function pulled back from P₀ = span(1_T, (3,−5,7,2,−11)): zero braid-plane defect,
      and Ψ_T(s_T f) = −13/8.
  - `gap.py`: exhibits the gap.

**Remark (the strong relative Theorem N is false, harmlessly).** Step 1 does not give Λ_N = 0 on
𝓕_𝒫 = {f : D_P f = 0 for all P ∈ 𝒫}.
- Take for each T a finite combination of point values Ψ_T on ℝ^T that kills linear functions
  and two-dimensional ReLUs. Example: Ψ_T(g) = Σ_{x∈{u, v, −u−v}} [g(x) − g(−x)], with u and v
  zero-sum on T.
- Such Ψ_T vanishes on ker D. So Ψ_T = φ_T ∘ D for some φ_T ∈ V_{P_T}*, where D(g) is the defect
  of g as a function on ℝ^T/ℝ1_T ≅ X/P_T, up to a linear term.
- Let

    Λ⁰(f) = Σ_{|T|=3} [ φ_T(D_{P_T}(f)(1_T⁺)) − Ψ_T(s_T f) ].

  Here 1_T⁺ is a one-sided atom inside τ_T. The first term is supported on 𝒫, and the second is
  a first-order finite germ functional at 1_T.
- *Λ⁰ kills R1h and every σ(generalized star).*
  - For centres in T, both terms are φ_T(D(σ(g₀))), where g₀ is the face restriction at T.
  - For centres outside T, D_{P_T} = 0 (no normal is orthogonal to P_T), and s_T is linear, 0, or
    a two-dimensional ReLU.
- *Λ⁰(max₅) = 0*, since both terms are φ_T(D(max₃)).
- *But Λ⁰ is nonzero on 𝓕_𝒫.*
  - Take f = F∘π, with π: X → X/P₀, F = max(0, ℓ₁, ℓ₂) in general position, and P₀ ∋ 1_T a
    generic plane not in 𝒫.
  - f has defects only on P₀, so f ∈ 𝓕_𝒫. Its slice s_T f = F∘π|_{ℝ^T} is a two-dimensional
    maximum of three linear forms.
  - With Ψ_T(s_T f) ≠ 0 and Ψ_{T′} = 0 for T′ ≠ T, Λ⁰(f) ≠ 0.
- So the germ part Λ_N⁰ = −Σ_T Ψ_T(s_T ·) kills R1h and every 𝒫-invisible generalized star, but not
  𝓕_𝒫.

So Theorem BN needs Step 3, not just Step 1.

**A computed side check: tangential kinks along the braid 2-skeleton** (scratch `skel/`, exact
rationals).
- *Family.* Λ(f) = Σ_S α_{|S|} f(1_S) + Σ_{S⊂T} Σ_ρ J_ρ ψ_{|S|,|T|}(ρ), S₅-symmetric. The inner
  sum runs over the kinks ρ (with jumps J_ρ) of b ↦ f(1_S + b1_T), and
  ψ ∈ span{1, ρ, 1/ρ, ρ², 1/ρ²}.
- So the family is ray values plus weighted tangential kinks along the 2-cones of the braid fan.
  The kinks are jump values of f at points of braid 2-cones.
  - For ψ = 1 and ρ the terms are germ functionals: Σ J = f(1_T) − f′(1_S; 1_T) and
    Σ Jρ = f(1_S) − f′(1_T; 1_S). So full rank for the basis {1, ρ} in the general case is
    already predicted by Theorem N. Only 1/ρ, ρ² and 1/ρ² test anything new.
  - Those terms are not obviously of the pure types above. For example,
    Σ J/ρ = 2∫₀^∞ (φ(b) − φ(0) − bφ′(0)) b⁻³ db is a germ-renormalised infinite measure, a
    germ/integral mixture.
- *Braid case.* Constraints from braid stars, ReLUs of zero-sum normals and linear functions
  leave a one-dimensional solution space, for the bases {1, ρ} and {1, ρ, 1/ρ}. It separates
  max₅ − mean, as Theorem L predicts. With all five basis functions the solution space is
  two-dimensional (referee).
- *General case.* With the stars drawn as a mix (30% braid, 70% general), the system has full
  rank (16, 22 and 34
  unknowns for 2, 3 and 5 basis functions; also for a reduced ansatz, over four seeds). So no
  certificate of this shape exists for these bases.
- Kink extraction was checked against direct evaluation (0 mismatches in 9600).

Scratch: `defect/`, `skel/`.

**Independent check of §22 (2026-12-26).** A referee re-derived §22 by hand and with its own
exact-rational code (scratch `referee22/`: symbolic germs and double germs, and a separate
sector-linearity check).
- Verdict: Theorem B is correct as stated.
- Found:
  - an error in the proof of (D1): connectivity of H minus 2-cones is false, but the
    codimension-2 argument above fixes it;
  - a factual slip in the "Mixtures" paragraph: the germ converges, but to the wrong limit;
  - wording: "quarter" (it is a sector of angle ≈ 104.5°), normalisation of D(max₃), max₅ vs
    max₅ − mean, one-sided atoms, reachability per centre, "continuum", "general position",
    "equivalently every admissible π", and "Z_P is proper algebraic" (it is contained in one);
  - sharper statements: the exact braid exceptional set {αv_d = 1} ∪ {α′v′_f = 1}; the case
    B = {n_b} needs no genericity, while B = {n_c} does (the κ-example); witnesses for the other
    pure types; and an unreachable rational plane.
- All are fixed above.
