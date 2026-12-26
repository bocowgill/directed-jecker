# Reproductive values bound fixation on weighted directed graphs

This Lean project formalizes the directed extension in page 2 of the Jecker
companion proof. It is a draft for Palomar.

## Model and results

Let $P=(p_{ij})$ be a finite row-stochastic matrix with strongly connected
positive support. At each birth–death Moran step, choose a parent in
proportion to fitness. If the parent is at site $i$, replace site $j$ with
probability $p_{ij}$. Both types use the same matrix. Self-replacement is
allowed. Write $\rho_r(S)$ for the eventual fixation probability from the
mutant set $S$, with resident fitness one and mutant fitness $r$.

At neutrality, the singleton values $v_i=\rho_1(\{i\})$ are positive, sum
to one, and satisfy the reproductive-value identity

$$
  \sum_j p_{ij}v_j=\Bigl(\sum_j p_{ji}\Bigr)v_i,
  \qquad \rho_1(S)=\sum_{i\in S}v_i .
$$

For **every** site $m$ minimizing $v$, **every** site $M$ maximizing $v$,
and every $r>1$,

$$
  \rho_r(\{m\})\le \frac{1-r^{-1}}{1-r^{-n}}\le\rho_r(\{M\}).
$$

Both inequalities are strict if any column sum differs from one. If $P$
is doubly stochastic, the exact formula for **every** mutant set is

$$
  \rho_r(S)=\frac{1-r^{-|S|}}{1-r^{-n}} .
$$

The same extremizing sites work for all $r>1$, since they are chosen by
neutral fixation. In particular, a beneficial mutant cannot beat the
well-mixed benchmark at every starting site.

## Lean verification

- [Model.lean](DirectedJecker/Model.lean) defines the process using
  finite-horizon probabilities and proves the first-step equation for
  their supremum.
- [Neutral.lean](DirectedJecker/Neutral.lean) identifies the reproductive
  values using the finite balance operator and neutral harmonicity.
- [Product.lean](DirectedJecker/Product.lean) proves the product drift
  from the balance of weighted flow across each mutant–resident cut.
- [Results.lean](DirectedJecker/Results.lean) proves both extremal bounds,
  their strictness, and the exact equality case.
- [Proof.md](Proof.md) gives the argument and source alignment.

The standalone [Challenge.lean](Challenge.lean) contains the four
statements and their definitions. Its four theorem placeholders are
intentional. [Solution.lean](Solution.lean) imports the proofs and prints
their axioms. [comparator.json](comparator.json) selects all four results.

With Elan installed, use the committed Lean 4.36.0 and Mathlib pins.

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake comparator --paranoid --config=comparator.json
```

The standard Comparator sandbox requires Linux. The repository includes
a manual Palomar preflight workflow. [Draft metadata](formalization.yaml)
· [Apache-2.0 license](LICENSE)
