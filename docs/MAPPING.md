# Theorem 1.1 and its Lean proof

[Theorem 1.1, p. 2](../paper/fixed-input-controllability.pdf#page=2)
of the **16-page v1.0.0 paper** is the proposition
[`FixedInput.Paper.Theorem_1_1`](../FixedInput/Statement.lean).
The file imports only Mathlib. The closed proof
[`FixedInput.theorem_1_1`](../FixedInput.lean) has exactly this type.
The [validation instructions](../VERIFY.md) describe how to check that
identity in Lean and in the stream sent to the replay programs.
For the file and line of each selected declaration, see the
[101-entry crosswalk](../verification/crosswalk.tsv). Its `proof`
column is checked against an export containing just the theorem and
its transitive dependencies. The labels are `root` for Theorem 1.1,
`dependency` for results in that export, and `additional` for separately
replayed results, such as the equivalence of the code language to
rational polynomials. An `alternative` in the `role` column describes
a different way of establishing the property used in the paper.

The symbol `GCAt f C` always fixes the two scalar values before either
endpoint is chosen. Arbitrarily large input values occur in an intermediate
linear-algebra argument for producing small pulses. The constructed
controls for the actual steering assertion have just the prescribed
values. The earlier unrestricted-amplitude classification has no role as a
premise of the reduction.

## Statement crosswalk

Names in the middle column are in `FixedInput.Paper`. All other local
names below have prefix `FixedInput.` unless indicated otherwise.

| Paper | Statement | Proof and audit point |
| --- | --- | --- |
| (1.1), p. 1 | `State`, `Field`, `Table`, `WellFormed`, `evaluate`, `Represents` | [`rational_syntax`](../FixedInput/Syntax.lean) proves both directions for every positive dimension and arbitrary rational polynomials in the state and scalar input. |
| (1.2), p. 1 | `Word`, `Solution`, `GCAt` | [`word_iff` and `controls_paper`](../FixedInput/Words.lean) identify the duration and strict-partition descriptions with the same arrival time. [`controls_words`](../FixedInput/Semantics.lean) connects AC steering to concatenated segments for continuous fields. |
| General classifications, pp. 2, 5–6 | `Valid`, `Success`, `Pi2`, `Sigma2`, `Complete`, `Classified Valid` | [`Upper.check_pr`, `Upper.criterion`, `Upper.both`](../FixedInput/Upper.lean), [`classify_domain` and `Encoding.general`](../FixedInput/Classification.lean). Both success and failure require a valid code. |
| One family, (1.3), p. 2 | `Family.distinct`, `before_last`, `quadratic`, `at_origin`, `absent`, `member` | [`Model`](../FixedInput/Model.lean) stores integer multivariate polynomials and an actual zero coefficient. [`Positions.realize`](../FixedInput/Realization.lean) obtains these once, for all indices. |
| Effective family and both classifications, pp. 2, 12, 16 | `Family.computable`, `injective`, `represents`, `decidable`, `both` | [`Encoding.inverse` and `decidable_family`](../FixedInput/Encoding.lean), [`Encoding.represents`](../FixedInput/Syntax.lean), [`Encoding.reduction` and `Encoding.restricted`](../FixedInput/Classification.lean). The restricted domain is exactly the range of the same code function. |
| Complete solutions, pp. 2, 12–13 | `GlobalSolutions`, `Family.solutions` | [`GlobalODE.solve`](../FixedInput/GlobalODE.lean), [`Tower.complete`](../FixedInput/Complete.lean), [`drift_tower`](../FixedInput/Body.lean), [`dynamics`](../FixedInput/Spectrum.lean). Arbitrary initial time and state, a unique solution on all of $\mathbb R$. |
| (1.4), p. 2 | `Tot`, `kappa`, `amplitudes`, `Family.spectrum` | [`Dynamics.of_criterion`](../FixedInput/Spectrum.lean) uses [`physical_uniform`](../FixedInput/Conjugate.lean), [`Uniformly.exact`](../FixedInput/Exact.lean) and the obstruction. [`Encoding.amplitudes`](../FixedInput/Classification.lean) transfers to (1.2). |
| Invariant set, pp. 2, 8–9 | `Trapped`, `Family.invariant` | [`force_ceiling`](../FixedInput/Ceiling.lean), [`core_obstruction`](../FixedInput/Barrier.lean), [`physical_obstruction`](../FixedInput/Conjugate.lean), [`Obstruction.transport`](../FixedInput/Realization.lean). [`Paper.Trapped.forward`](../FixedInput/Consequences.lean) gives every time of the interval. |
| Consequences, p. 2 | `Family.at_one`, `code_iff`, `at_two`, `infimum`, `below`, `at_one_failure` | [Consequences](../FixedInput/Consequences.lean) imports the statement alone. [`threshold_checks`](../FixedInput.lean) tests both threshold outcomes on one common witness family. |

### Conventions that matter

* A row is a list of terms. Each term contains an integer numerator, a
  positive natural denominator and two lists of variable indices. Repetition
  gives powers. The header requires positive dimension, a single input and
  the correct number of rows. The input index is zero. Invalid descriptions
  are excluded from **both** sets in each classification, as specified on
  p. 5. `Denumerable.ofNat` and `Encodable.encode` supply the table numbering.
* Signed words use real $\sigma_i\in\{-1,1\}$ and real $d_i>0$.
  The cuts start at zero, have adjacent differences $d_i$, and end at
  $\sum_i d_i$. The solution is absolutely continuous (AC) on this
  entire closed interval and solves the equation almost everywhere.
  The value at a switch is assigned to the right piece, with the last
  value at the endpoint. Outside the interval the sign can be extended
  arbitrarily. For length zero the endpoints coincide by `empty_word`.
* `GCAt` quantifies first over the ordered pair. Length, signs and times
  are existential inside that quantifier. There is no prescribed time,
  rational-time restriction or terminal tolerance. The general decision
  predicate uses $C=1$ exactly.
* `GlobalSolutions` takes Lebesgue-a.e.-measurable inputs with an essential
  bound on each compact interval. This includes every locally essentially
  bounded measurable input. `Trapped` needs only an a.e. bound on the
  interval and the AC solution there. The set may depend on the index and
  amplitude. Its closure, properness and interior condition at the origin
  are separate fields of the existential assertion. Zero amplitude is also
  covered by the obstruction. The successful set only counts $C>0$.
* The dimension is $n=k+1$. Lean's `Fin.last k` is the paper's last
  coordinate $n$. The three other indices are strictly earlier. The fixed
  vector $g$ and the function producing codes are chosen before the
  universal quantifiers over indices, amplitudes, inputs and endpoints.
* The proof is existential, in the same sense as the fixed-list argument
  on p. 16. It proves total computability, a computable left inverse and a
  decidable range with a single finite table built in. It does not print
  a numerical dimension or extract the enormous Diophantine witness as
  an executable list of coefficients.

### Why unrestricted controllability cannot settle (1.4)

The [tests of the statement](../FixedInput/Consequences.lean) use
Mathlib's program indices 0 and 11. Index 0 is the constant-zero
program. Index 11 searches the successor function for a zero.
The [joint example](../FixedInput.lean) takes its two systems from
one family supplied by the main theorem.

| Index | Prime | $0<C<1$ | $C=1$ | $C>1$ |
| --- | --- | --- | --- | --- |
| 0 | 2 | Trapped | Exact steering | Exact steering |
| 11 | 37 | Trapped | Trapped | Exact steering |

Both systems allow exact steering with $C=2$. At $C=1$ the second
one cannot escape a proper closed set even with measurable inputs
in $[-1,1]$. This distinguishes the predicates on the very same
systems, without a numerical simulation.

## How the proof closes

### Compact certificates, §2, pp. 5–6

[Duration](../FixedInput/Duration.lean) enumerates the countable type
$\sum_\ell(\mathrm{Fin}\,\ell\to\mathrm{Bool})$. Only durations vary in
each smooth endpoint map. The proof uses Sard's theorem from an initial
point, finds a regular prefix and appends a fixed suffix to the target.
Local invertibility of the suffix preserves surjectivity of the duration
derivative. This is the forward version of the paper's backwards argument.
Local flow domains suffice, even for general polynomial fields with finite
escape times.

[Slices](../FixedInput/Slices.lean) chooses a right inverse of that
derivative and perturbs the affine duration table rationally inside an open
tracking condition on the compact parameter cube. [Upper](../FixedInput/Upper.lean)
uses the earlier development's finite grid and Euler certificate machinery,
in particular `GC.Cert.certificate_with`, `program_iff` and `family_hit`.
It adds a primitive recursive restriction on **every** amplitude in the
certificate. `Upper.readRun` recovers a Boolean word from the selected
script. In the other direction `Upper.make_allowed` builds the restricted
script from the regular sign list. This proves an equivalence with a
universal natural box index followed by an existential natural certificate
and a primitive recursive test.

### Program index and scalar inequality, §3, pp. 6–9

[Arithmetic](../FixedInput/Arithmetic.lean) uses Mathlib's
`Nat.Partrec.Code.eval`. The prefix condition is $i<j$, so the empty
prefix is always allowed. Counting smaller primes recovers $e$ from
$\kappa_e=\operatorname{nth}(\mathrm{Prime},e)$. `triple_re` verifies
enumerability of (3.1). [DPRM](../FixedInput/DPRM.lean) invokes the
pinned proof of the Davis–Putnam–Robinson–Matiyasevich theorem and a
quadratic presentation to prove `universal`. It supplies the exact
projection required by [`Table.spec`](../FixedInput/Table.lean).
The distinguished integer positions are `gain`, `cost` and `index`.
The homogeneous coordinate is separately fixed at one.

[Budget](../FixedInput/Budget.lean) proves the bounded and unbounded
alternatives directly. `Good e C` means $C>1$ or $C=1$ and totality.
If it holds, `Table.high` provides arbitrarily large forcing with a
strictly interior mean $|\mu|<C$. Otherwise `Table.finite` supplies a
common upper bound. In particular, at $C=1$ the slack in $\mu$ can depend
on the chosen witness.

[Core](../FixedInput/Core.lean) proves the rotation cancellation and the
derivative of $V=e^r(H+\langle z,\Theta\rangle)$ in (3.6).
[Forcing](../FixedInput/Forcing.lean) proves the leakage bound
$\kappa^2s^2/16$ and treats positive forcing before dividing by $s$.
[Lattice](../FixedInput/Lattice.lean) and [Selection](../FixedInput/Selection.lean)
recover the unit homogeneous coordinate, the quadratic equalities and the
prime selector. [Ceiling](../FixedInput/Ceiling.lean) gives an explicit
large-radius cutoff. The smallness needed for rounding is uniform over
the auxiliary Diophantine coordinates. The resulting $K>0$ satisfies
$e^rF\le K s^2$ for **all** states and $|U|\le C$. [Barrier](../FixedInput/Barrier.lean)
uses absolute continuity and the last time below the barrier to deduce
invariance of $\{V\le K\}$. The smooth height readout vanishes at zero
and is onto. These facts give the interior and properness assertions.

### A different periodic actuator, §4, pp. 9–11

Theorem 1.1 asks for the existence of **one** fixed dimension. The
formal proof uses a larger state and proves the required properties
directly. It makes no claim to compute the paper's particular dimension
or to prove the estimates for its chosen companion matrix.

For $m=\dim(\nu)$, [Rotor](../FixedInput/Rotor.lean) and
[Jet](../FixedInput/Jet.lean) take $m+1$ real planes, stored as complex
coordinates. With $j=0,\ldots,m$ the driver and observations are

$$
\dot q_j=\mathrm i(2j+1)q_j+U,\qquad
\dot\nu_i=(\operatorname{Re} q_{i+1})^2-(\operatorname{Re} q_0)^2,\qquad
\dot p=\nu_p .
$$

Here the middle equation uses the numbering of $\nu$ by `number`.
The real components vanish at the constant-input equilibrium
$q_j^\mu=\mathrm i\mu/(2j+1)$. This replaces (4.1)–(4.2).

1. Translations produced by finite pulses form a subspace containing the
   equilibrium vector and invariant under the free rotations. Finite
   dimensionality gives closedness, so differentiating the rotations
   gives invariance under the generator. Cyclicity yields all translations
   in `Rotor.all_kicks`.
2. [Orbit](../FixedInput/Orbit.lean) computes the **exact** one-period
   observation integral. Its components are the period times differences
   of half squared moduli. A common offset makes all prescribed squared
   moduli nonnegative, proving `Rotor.output_surj`.
3. In [Loops](../FixedInput/Loops.lean) and
   [Impulse](../FixedInput/Impulse.lean), the increments of loops form
   convex cones by concatenation and square-root scaling. Inserting
   repeated free periods, or waiting at a prescribed $\nu$, produces
   affine arithmetic rays in every direction. [`cone_full`](../FixedInput/Cone.lean)
   proves that the cones contain the whole space, using finite-dimensional
   convexity to pass from density to actual membership. This proves
   `jet_loops` and `frame_loops`.
4. [Recipes](../FixedInput/Recipes.lean) combines fixed finite pulses
   along basis directions, scaled continuously about an equilibrium.
   Repetition permits an arbitrarily small bound on their amplitude
   deviation for compact sets of desired increments. [`fronts`](../FixedInput/Front.lean)
   reaches the requested $(q,\nu,p)$ exactly. These facts and
   [`operate`](../FixedInput/Rest.lean) supply the uses of Lemmas 4.1–4.2.

The small change of mean in (4.3) is bypassed. In
[`world_uniform`](../FixedInput/Steering.lean), first construct the
initial and terminal corrections for all candidate resting means in
$[-C,C]$, using the actuator around zero. Evaluate the initial segment
forward and the terminal segment backwards. Their height requirements
have a common bound by compactness. Now choose one strictly interior
mean and one gain site that work for all pairs under consideration.
No change of mean at fixed core state is needed.

### A quadratic realization and complete flow, §5, pp. 11–13

[Height](../FixedInput/Height.lean) uses $q_*=\operatorname{Re}q_0$,
so $\dot q_*=U-\operatorname{Im}q_0$. Its translation
$H=H_0+q_*s^2x_1$ cancels the input in $\dot H_0$.
The elimination of higher degrees uses an alternative to Construction 5.1.

* [Terms](../FixedInput/Terms.lean) indexes the registers by ordered
  four-tuples of letters from $1,x_i,y,s,r$. A blank evaluates to one,
  so these products $A_i$ also include lower degrees and the constant.
  [Expansion](../FixedInput/Expansion.lean) and
  [Coefficients](../FixedInput/Coefficients.lean) prove an identity
  $P_0=\sum_i T_i A_i$ with integer quadratic coefficient functions
  $T_i(q,\nu_p,p)$ independent of the program. They vanish at
  $\nu_p=p=0$. The object `expansion` is constructed, with no external
  hypotheses on its coefficients.
* [Differentiate](../FixedInput/Differentiate.lean) proves
  $\dot A_i=\sum_j c_{ij}A_j$. In particular the $-s^2$ part of
  $\dot r$ can use one factor $s$ in the tuple and one in its coefficient.
  [Shift](../FixedInput/Shift.lean) removes the first letter and appends a
  blank to define a linear map $L$ on the register inputs. The empty
  tuple contributes zero to $L$. The proof gives $L^5=0$ and a continuous
  right inverse $I+L+\cdots+L^4$ of $I-L$.
* [Rack](../FixedInput/Rack.lean) uses
  $\dot\rho_j=-b\rho_j+T_j+((I-L)\eta)_j-\sum_i\rho_i c_{ij}$
  and $\dot h=-bh-\eta_{\rm empty}$. The product rule for
  $H_0=h+\sum_i\rho_i A_i$ cancels the extra terms. At rest the map
  $\eta\mapsto\dot\rho$ is onto by `release_prepare` and `extra_free`.
  The proof of [`lift_deriv`](../FixedInput/Height.lean) recovers the
  equations in $V$ coordinates. [`coords`](../FixedInput/Conjugate.lean)
  gives the global homeomorphism with explicit inverse. The registers
  have unrestricted initial and terminal values.
* [GlobalODE](../FixedInput/GlobalODE.lean) uses a weighted contraction
  on the full real line for continuous, time-dependent Lipschitz
  equations. [Triangle](../FixedInput/Triangle.lean) solves successive
  affine blocks under any continuous displacement. For a measurable input,
  [Complete](../FixedInput/Complete.lean) subtracts the AC primitive of
  $U$ times the input vector. The displaced equation is classical. Adding
  back the primitive and applying the converse argument to every competing
  solution proves existence and uniqueness for arbitrary initial time.
  [Body](../FixedInput/Body.lean) proves the block conditions, including
  the full register block, and [Spectrum](../FixedInput/Spectrum.lean)
  transports them to the final coordinates.
* [Quadratic](../FixedInput/Quadratic.lean) proves integer degree bounds.
  [Wire](../FixedInput/Wire.lean) sends the input to the last coordinate
  by a permutation and an integer shear with integer inverse. The
  distinguished coordinates are $u_\diamond,z_{\diamond,1},z_{\diamond,2}$.
  [Positions](../FixedInput/Positions.lean) shows that only their indicated
  product varies. At frequency parameter zero the row indexed by $i_3$
  has fixed polynomial
  $s v_{\diamond,2}-b z_{\diamond,2}$. [`model_of_rows`](../FixedInput/Model.lean)
  proves the coefficient equality in $\mathbb Z[X]$ itself.

[Dimension](../FixedInput/Dimension.lean) checks the size of this
particular construction. With $d$ variables in the fixed homogeneous
presentation besides the coordinate constrained to be one, let
$D=d+2$, $R=(D+4)^4$ and $M=3D+5+R$. The $R$ registers correspond
to ordered four-tuples over $D+4$ letters. The oscillator bank has
$2(M+1)$ real coordinates, the two groups $(p,\rho)$ and $\nu$ have
$M$ each, and the base, rotating planes and scalar height have $3D+3$
together. Thus $n=3D+4M+5$. The equality is part of
[`exists_model`](../FixedInput.lean). Only the existence of a single
fixed dimension appears in Theorem 1.1. The count on p. 12 uses the
paper's companion matrix and weighted monomials.

### Uniform transfer and removal of intermediate amplitudes, §6, pp. 13–16

[Plan](../FixedInput/Plan.lean) uses finite lists with common durations
and continuous, parameter-dependent amplitudes in $[-C,C]$.
[`Transfer`](../FixedInput/Exact.lean) asks to land in every open
neighbourhood of the terminal graph. For a compact parameter set this
allows a common error tolerance. `Transfer.trans` first fixes the suffix,
then pulls back the final neighbourhood through it. This ordering allows
a long hold whose length depends on the tolerance.

[Rest](../FixedInput/Rest.lean) makes the preparation and restoration
errors tend to zero uniformly. [Transport](../FixedInput/Transport.lean)
proves (6.1) by a hold of length $1/\epsilon$. [Hold](../FixedInput/Hold.lean)
proves (6.2) by a hold of length $1/\epsilon^2$ and checks the exact reset
in (6.4). [Gain](../FixedInput/Gain.lean) realizes arbitrarily high values
in (6.3) from the arithmetic witness. [CoreMove](../FixedInput/CoreMove.lean)
composes base motion, gain and reset. [Vertical](../FixedInput/Vertical.lean)
restores the auxiliary registers by their independently prescribed rest
rates. [Steering](../FixedInput/Steering.lean) joins this compact-family
construction to the two endpoint corrections.

For the final switching step [Split](../FixedInput/Split.lean) uses
$+C$ for the fraction $(1+u/C)/2$ of each subinterval and $-C$ for
the remainder. The first derivative of the endpoint discrepancy, measured
after the remaining ideal flow, vanishes at step size zero.
[Uniform](../FixedInput/Uniform.lean) and [Switch](../FixedInput/Switch.lean)
bound that discrepancy uniformly on compact sets and telescope the errors
in `Regular.iter_error`. This replaces the Gronwall estimate in §6.3.
Zero-length pieces are removed by exact reachability at time zero.
[`Uniformly.exact`](../FixedInput/Exact.lean) constructs a continuous
signed endpoint map $A$ within distance one of the identity on the
closed unit ball about $Q$. Brouwer applied to $Y\mapsto Q+Y-A(Y)$
gives **equality** to $Q$ for an actual finite switched trajectory.

### Closing the reductions

[Encoding](../FixedInput/Encoding.lean) inserts the prime square as the
first numerator of row $i_3$. Its remaining factors and all other entries
are fixed. The inverse reads the numerator, takes the natural square root
and counts smaller primes. Membership in the image is equality to the
entire rebuilt code. This also rejects malformed tables and non-prime
squares. Other valid encodings of an equal polynomial are still covered
by the general classification.

[Classification](../FixedInput/Classification.lean) combines the upper
bound with `GC.Arithmetic.total_complete` and `not_total_complete`
through `GC.Target.hard` and `classify`. These are general computability
lemmas. The same code function witnesses hardness for both domains, with
opposite membership tests. [The root proof](../FixedInput.lean)
instantiates the fixed list by `universal`, constructs the model with
`model_of_table` and discharges `from_model`. The final theorem has no
parameter for a table, an estimate, an ODE solver or a reachability
assumption.
