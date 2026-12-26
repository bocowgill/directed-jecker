# Proof and relation to the undirected theorem

## Neutral fixation and the balance equation

The Lean process starts with the fixation indicator and iterates the
one-step expectation. At positive fitness this produces increasing
finite-horizon probabilities bounded by one. Their limit has the given
absorbing values and is harmonic. Strong connectivity supplies an incoming
positive edge from the complement of each nonempty proper mutant set.
A subharmonic function attains its maximum at an absorbing configuration.
To see this, choose a maximizer with the fewest mutants. At a mixed
maximizer the incoming edge would give a strictly negative drift term
and all other terms would be nonpositive.

Write $T_i=\sum_j p_{ji}$. The linear map on site values
$Lw=Pw-\operatorname{diag}(T)w$ has output with coordinate sum zero.
Since the population is nonempty, $L$ has a nonzero null vector. The
absolute value of a null vector satisfies $L|w|\ge0$ by the triangle
inequality. Its coordinate sum is zero as well, so $L|w|=0$. Strong
connectivity propagates any zero coordinate along outgoing edges. Thus
$|w|$ is positive everywhere and can be normalized to sum to one.

For these normalized weights $v$, summing the balance equations over $S$
and cancelling the internal terms gives

$$
  \sum_{i\in S,\,j\notin S}p_{ij}v_j
  =\sum_{i\in S,\,j\notin S}p_{ji}v_i.
$$

The weight sum on the mutant set is therefore harmonic at neutrality
and has the required boundary values. The maximum principle identifies
it with neutral fixation, including from each singleton. This proof
constructs the reproductive values directly from the balance operator.

## Fixation bounds and equality

For $c>0$, let $a_i=(1+cv_i)^{-1}$ and $F(S)=\prod_{i\in S}a_i$.
The unnormalized drift of $1-F$ is

$$
  c F(S)\sum_{i\in S,\,j\notin S}p_{ij}v_j(ra_j-1).
$$

An insertion into $S$ multiplies $F$ by $a_j$, while a deletion divides
it by $a_i$. The cut identity gives the displayed formula after summing
the two changes. Let $B(S)=(1-F(S))/(1-F(V))$. If the drift is nonpositive,
the maximum principle gives $\rho_r(S)\le B(S)$. If it is nonnegative,
the comparison reverses.

Take $c=(r-1)/v_m$ at a neutral minimum. Then $a_m=r^{-1}$ and every
factor is at most $r^{-1}$. The nonpositive drift gives the upper bound
at $m$, using $F(V)\le r^{-n}$. At a neutral maximum $M$, every factor
is at least $r^{-1}$ and the two comparisons reverse. When $v$ is
nonconstant the product comparison is strict on each side. A constant
positive balance vector forces every column sum to be one.

For a doubly stochastic kernel the neutral values are all $1/n$. The
factors above are then all $r^{-1}$ at $c=n(r-1)$, so the drift is zero.
Normalizing the barrier gives the exact cardinality formula. This
establishes equality for both singleton bounds precisely in this case.

## Sources and scope

This project formalizes the weighted directed theorem on page 2 of
the Jecker companion proof. The parent formalization concerns the
simple undirected case. In that case $v_i$ is proportional to the
reciprocal of the degree. The directed theorem uses strongly connected
positive support and a shared replacement matrix, with no reversibility
assumption. [Companion proof at the pinned commit](https://github.com/bocowgill/jecker-universal-amplifier/blob/66b4a6fec67ced1252cacaf69dfcec2c1029418b/Proof.tex)

Reproductive values are established in the literature on graph-structured
populations. Adlam, Chatterjee and Nowak study amplification under
adversarial placement. The present formalization certifies the finite
bounds and exact equality class in the companion theorem. Priority
for the exact comparison is open to further checking.
[Allen et al.](https://doi.org/10.1371/journal.pcbi.1008695)
· [Adlam, Chatterjee and Nowak](https://doi.org/10.1098/rspa.2015.0114)
