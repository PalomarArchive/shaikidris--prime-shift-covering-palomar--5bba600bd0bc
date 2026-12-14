# Covering Primes in an Interval by Shifts to Other Primes (Lean 4)

This repository formalizes prime covering by shifts from Theorems 1–4 of
Idris Ali Shaik’s strengthened manuscript, *The minimum number of shifts of size
at most $D$ covering a fixed proportion of primes in $(X,X+X^\theta]$ is of
order $\log X/\log\log(D/\log X)$*. The earlier deposited edition and the
registered formalization give the context for the three retained declarations.
[Earlier manuscript, Zenodo v1.1](https://doi.org/10.5281/zenodo.24746880) ·
[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000119&version=1) ·
[Source provenance](SOURCE_PROVENANCE.md)

Let $P$ be the primes in $(X,X+X^\theta]$, with real start $X$. One finite set
of nonzero integer shifts $h$ is used for the whole block, with $|h|\le D(X)$.
A shift covers $p\in P$ if $p+h$ is prime. An in-block cover also requires
$p+h\in P$. Write $L=\log X$, $A=\log L$, $g=\log\log(D(X)/L)$, and let
$\gamma$ denote the Euler–Mascheroni constant.

## Selected declarations

The seven declarations below are selected by [`comparator.json`](comparator.json).
Their statements are in [`Challenge.lean`](Challenge.lean) and their proofs are
exposed by [`Solution.lean`](Solution.lean).

### Fixed-fraction results also selected in Palomar v1

- `PrimeShifts.minShiftCover_shortInterval_order`. For fixed $1/2<\theta\le1$
  and $0<c<1$, assume an eventual prime-supply bound $|P|\ge c_0X^\theta/L$
  for some $c_0>0$. If $D(X)\le X^\theta$ eventually and $D(X)/L\to\infty$,
  the minimum size of a shift set covering at least fraction $c$ has order
  $L/g$. The lower bound permits external prime targets, the upper bound uses
  in-block targets, and the order constants are uniform over $D$.
- `PrimeShifts.minShiftCover_dyadic_order`. The same bounds hold on $(X,2X]$
  for $0<c<1$ with $D(X)\le X$ eventually and $D(X)/L\to\infty$. The prime
  number theorem supplies the dyadic prime count.
- `PrimeShifts.minShiftCover_sharp_fraction`. For $0<\theta\le1$, $0\le c<1$
  and $\lambda>0$, assume $|P|\ge\lambda_0X^\theta/L$ eventually for every
  $0<\lambda_0<\lambda$. In the same radius regime with cap $X^\theta$, for
  every fixed $\eta>0$ and all sufficiently large $X$, an in-block cover of
  fraction at least $c$ exists with at most
  $(e^{-\gamma}c/(\lambda(1-c))+\eta)L/g$ shifts.

The lower bound combines a Selberg sieve estimate for each shift with Hölder
bounds on moments of its singular-series factor. For the in-block constructions,
partitioning into short subintervals and reduced residue classes modulo a
primorial gives many pairs at allowable distances. A finite greedy argument
then chooses shifts from those differences. The v1 short-interval order theorem
keeps the supply bound as a hypothesis. The explicit dyadic count in the second
declaration comes from PNT+.

### Theorem 1 — Fixed-fraction and several-partner covers

`PrimeShifts.theorem_1_fixed_fraction_and_several_partner_covers` gives the
fixed-fraction order $L/g$ for $1/2<\theta\le1$ and $0<c<1$ when
$D(X)\le X^\theta$ eventually and $D(X)/L\to\infty$. Under the same radius
conditions it gives explicit in-block upper coefficients $e^{-\gamma}\Phi(c)$
for signed shifts and $e^{-\gamma}c/(1-c)$ for positive shifts, each with any
fixed positive slack. Here $\Phi(c)=-\log(1-c)$ for $c\le1-e^{-1}$ and
$\Phi(c)=e^{-1}/(1-c)$ above that threshold. The positive-shift clause also
allows $c=0$.

If $D(X)\le X^\theta$ and $t(X)\ge1$ eventually and $D(X)/(t(X)L)\to\infty$,
requiring $t(X)$ distinct partners for each covered prime gives order
$t(X)L/\log\log(D(X)/(t(X)L))$. In both order results the lower bound allows
external targets and the upper bound uses in-block targets. For the
several-partner result, any positive coefficient strictly below
$(\theta-1/2)c/(2e^\gamma)$ gives an eventual lower bound. For
$7/12<\theta\le1$ another threshold is $s_\theta c/(2e^\gamma)$, where
$s_\theta=\theta-1/2$ above $3/5$ and $s_\theta=\theta-11/20$ otherwise. If
$D(X)\ge0$ and $t(X)\ge1$ eventually with $D(X)/(t(X)L)\to0$, even the set of
all admissible shifts gives $t(X)$ partners to a fraction tending to zero.

### Theorem 2 — Complete covers under Dirichlet GRH

`PrimeShifts.theorem_2_complete_cover_grh` assumes Dirichlet GRH. Take the
largest primorial $W\le\exp(L/A)$ and radius $R=\lceil\sqrt X L^2\rceil W$,
which is $X^{1/2+o(1)}$. For every fixed $1/2<\theta\le1$ and $\eta>0$, a
complete in-block cover exists for all sufficiently large $X$ with at most
$(e^{-\gamma}+\eta)L^2/A$ shifts of magnitude at most $R$. With the same
bound and radius, for each $R\le Y\le X$ there exists a cover of all primes
in $(X,X+Y]$ that also sends every integer in the block coprime to $W$ to an
in-block prime. The threshold in $X$ is uniform over these lengths $Y$.
A uniform prime-count estimate in reduced classes modulo $W$ bounds the
chance a source is missed by sampled shifts. Summing over the interior and
boundary sources gives the complete cover.

### Theorem 3 — Adaptive obstructions and density-one coverage

`PrimeShifts.theorem_3_adaptive_obstruction_and_density_one` shows that for
$7/12<\theta\le1$, $D(X)\le X$ eventually and $D(X)/L\to\infty$, any signed
list of at most $\lfloor CL/g\rfloor$ shifts for fixed $C\ge0$ leaves a
positive fraction of sources with every shifted value composite. This holds
even for a list chosen after seeing the block. If $1\le D\le ML$ for fixed
$M>0$, a positive missed fraction persists even with every admissible shift
and external targets allowed.

When $1\le D(X)\le X$ eventually, a budget $B(X)$ permits a missed fraction
tending to zero if and only if both $D(X)/L\to\infty$ and $B(X)/(L/g)\to\infty$.
This equivalence holds for signed shifts with external targets and for positive
shifts with in-block targets. The obstructions use second and fourth moments
of divisor weights on prime sources. For sufficiency, missed primes in the
same primorial residue class must be spaced farther apart than the range of
the chosen successive positive multiples.

On $(X,X+X^{3/4}]$, the theorem also gives the following bounds.

- Fix $37/100<\beta<3/4$. For $v(X)\to\infty$ with
  $v(X)\le\lambda_\beta(L/A)^{1/3}$ eventually for a positive constant
  $\lambda_\beta$, positive shifts up to $\lfloor X^\beta\rfloor$ give an
  in-block missed fraction at most $e^{-v(X)}$ with at most
  $(e^{-\gamma}+\eta)Lv(X)/\log(L/v(X))$ shifts, for each fixed $\eta>0$
  and all sufficiently large $X$. At $\beta=0.3701$ the theorem also gives a
  missed fraction at most $1/L$ using at most $(e^{-\gamma}+\eta)L$ shifts.
- For fixed $C,\varepsilon>0$, a greedy sequence starting empty and maximizing
  newly covered primes at each step over the same positive shift range leaves
  missed fraction at most $e^{-e^\gamma C}+\varepsilon$ after
  $\lfloor CL/A\rfloor$ steps. Such a sequence exists with at most that many
  shifts in the final set.
- For $0<\beta\le1$, $D=\lfloor X^\beta\rfloor$ and fixed $C,\varepsilon>0$,
  every signed list of at most $\lfloor CL/g\rfloor$ admissible shifts leaves
  a fraction at least $1-8e^\gamma C-\varepsilon$ with all shifted values
  composite. This explicit bound follows by summing sieve bounds over the list
  and excluding sources shifted to values at most one.

### Theorem 4 — Partner counts for one random list

`PrimeShifts.theorem_4_common_list_poisson_partner_law` concerns the same
three-quarter block, with $37/100<\beta<3/4$. At intensity $v=v(X)$ take the
largest primorial $w\le\exp(L/(A^2(1+v)))$. Draw a uniform $K$-element
subset of its positive multiples up to $\lfloor X^\beta\rfloor$, where
$K=\lceil vL\varphi(w)/w\rceil$. For every source, count how many shifts in
this one common list take it to primes in the block.

For each fixed $C\ge1$, if $1\le v(X)\le\lambda_{\beta,C}(L/A)^{1/3}$
eventually for the theorem’s positive constant $\lambda_{\beta,C}$, the
maximum relative error of the empirical frequencies against the Poisson
masses tends to zero in probability over the list, for integer counts
$0\le j\le Cv(X)$. In this regime $K\log(L/v(X))/(Lv(X))\to e^{-\gamma}$.
The total-variation distance to $\operatorname{Poisson}(v(X))$ tends to zero
in probability over the same draw if $1\le v(X)\le M$ eventually for a fixed
$M$, or if $v(X)\to\infty$ and $v(X)\le\lambda_\beta(L/A)^{1/3}$ eventually
for a positive constant $\lambda_\beta$. The theorem also gives
$K/L\to e^{-\gamma}$ at $v=A$ and $KA/L\to e^{-\gamma}v$ for fixed $v\ge1$.
The proof controls fluctuations across lists using prime-count estimates and
sampling without replacement. Truncating the partner counts and bounding the
Poisson tail gives the total-variation conclusions.

## Proof inputs and verification

The formal proofs supply the analytic inputs in Theorems 1, 3 and 4 through
`riemannHypothesis` and `LFunction_eq_zero_re` in the `Main` module of the
pinned Lean port of the development by Levent Alpöge with Claude. These three
declarations have no RH or GRH premise. Theorem 2 retains its Dirichlet GRH
premise. For the fixed-fraction lower bound the formalization uses Mathlib’s
Selberg sieve in place of the manuscript’s cited pair estimate. For Theorem 4
the formalization uses the full primorial and supplies progression estimates
through the linked critical-line theorems. The earlier v1 selection treats
short-interval prime supply as a hypothesis below the unconditional dyadic case.

The project uses Lean `v4.35.0`. `Challenge.lean` imports only Mathlib and
contains seven deliberate theorem holes. The selected solutions use PNT+ and
the GRH module port, with the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. The dependency pins and earlier local Comparator and kernel
checks are recorded separately. [Source provenance](SOURCE_PROVENANCE.md) ·
[Local verification](LOCAL_VERIFICATION.md)
