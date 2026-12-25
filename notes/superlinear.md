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
- Status: m = 5 checked by an exact-search MILP (scratch `chainmilp.py`: the maximum of
  |\hat{g₊}([5])| is 0, with or without g([5]) = 0; an independent run at m = 6 also gives 0,
  as the induction predicts). A hand proof of m = 5 is still needed.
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

**Consequence.** \hat{g₊}(U) depends only on g restricted to 2^U. So in any braid-model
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
