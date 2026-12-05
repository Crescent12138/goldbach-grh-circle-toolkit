# A Fourier large-value obstruction with prescribed class totals

The construction applies to positive weights on an arbitrary support of integer frequencies, with an arbitrary partition of bounded size. It produces one vector of positive, boundedly perturbed weights, with all class totals preserved exactly, that gives many large values on a prescribed frequency gate. The [Lean module](../../../lean/GoldbachCircleToolkit/ClassMassPerturbations.lean) verifies the finite clipping and centering step and an exact class-preserving exchange for complex tests. The asymptotic theorem below is a written proof.

## Theorem

On the circle with normalized measure \(\mu\), write \(e(t)=\exp(2\pi i t)\). Take \(H=1+\log n\), a support \(P_n\subset\{1,\ldots,n\}\), and base weights \(0<\ell_p\le H\) with total \(W\asymp n\). Fix \(0\le\alpha<1\) and \(1+\alpha<\tau<2\), and let \(T^2\asymp n^\tau H^4\). Let \(G\) be a frequency gate of measure \(g\gg n^{-\alpha}\) and suppose its normalized measure changes by \(o(1)\) in total variation under translations of size at most \(10^{-3}/n\), uniformly in the translation. An additional measurable excluded set \(E\) may have \(\mu(E\cap G)=o(g)\).

Fix \(K>0\) and \(0<\epsilon<1-\alpha\). For each sufficiently large \(n\), take any partition of the support into \(d\le n^{1-\alpha-\epsilon}\) nonempty classes, specified before choosing the new weights. There are positive weights \(w_p\) with \(\lvert w_p-\ell_p\rvert\le C\) that preserve every class total exactly and satisfy

\[
 \mu\left\{t\in G\setminus E:
  1.1T<\left|\sum_{p\in P_n}w_p e(pt)\right|<1.3T\right\}
 > K\frac{n}{T^2H^2}.
\]

The constant \(C\) may depend on \(K\), the fixed exponents and the comparison constants in the hypotheses. The same weights are used at all frequencies. The result concerns estimates uniform over allowed perturbations of the base coefficients.

## Proof

**Create peaks.** Set \(S(t)=\sum_p\ell_p e(pt)\), \(\delta=10^{-3}\), \(c=2(K+1)/\delta\), \(M=\lceil c n^2/(T^2H^2)\rceil\) and \(a=1.2T/W\). Take independent centers \(t_i\) uniform on \(G\) and independent random signs \(\sigma_i\). Let

\[
 \xi_p=2a\sum_{i=1}^M\sigma_i\cos(2\pi p t_i),\qquad
 S_{\rm raw}(t)=\sum_p\ell_p(1+\xi_p)e(pt).
\]

At \(t_i+u\), for \(|u|\le\delta/n\), the specified term in this expansion is \(a\sigma_iS(u)\), whose modulus differs from \(1.2T\) by at most \(1.2(2\pi\delta)T<.008T\). Denote the remaining terms by \(N_i(u)\). Write \(\langle f\rangle\) for the average over \(i\) and uniform \(u\) in this interval. Parseval gives \(\int|S|^2\le HW\). For fixed \(y\) and any nonzero integer \(b\), the expectation of \(|S(bt+y)|^2\) for uniform \(t\) on \(G\) is at most \(HW/g\), by bounding the restricted integral by the full-circle integral. Expand the cosines. For the two terms from each other center, bound the squared modulus of the sum by twice the sum of squares. Independent signs cancel terms across centers and against the base polynomial. Taking the expectation over the remaining centers gives

\[
 \mathbb E\langle |N_i(u)|^2/T^2\rangle
 \ll \frac{HW}{gT^2}+\frac{MH}{gW}=o(1).
\]

For an individual center, the probability of being within \(2\delta/n\) of another center is \(O(M/(ng))=o(1)\). The expected proportion of offsets that fail \(t_i+u\in G\setminus E\) is also \(o(1)\), by translation stability and the hypothesis on \(E\).

**Bound the sampling operator before choosing the correction.** Use the norm \(\|z\|_\ell^2=\sum_p\ell_p|z_p|^2\). For \(v(t)=(\sqrt{\ell_p}e(-pt))_p\), set \(X_i=v(t_i)v(t_i)^*/W\). These independent matrices satisfy \(0\preceq X_i\preceq I\), and Parseval gives \(\|\sum_i\mathbb E X_i\|\le\mu_*:=MH/(gW)\le n^{-(\tau-1-\alpha)+o(1)}\). Fix \(A>2/(\tau-1-\alpha)\). The upper matrix Chernoff bound gives \(\Pr(\|\sum X_i\|\ge A)\le n(e\mu_*/A)^A=o(1)\). On the complementary event \(F\), simultaneously for every coefficient vector \(z\) and common offset \(u\),

\[
 \sum_i\left|\sum_p\ell_p z_p e(p(t_i+u))\right|^2
 \le AW\|z\|_\ell^2.
\]

Multiplying the coordinates by \(e(pu)\) is unitary. The bound therefore holds even when the correction vector depends on the sampled centers and signs. [Tropp, Matrix Chernoff, Corollary 5.2](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf)

**Clip and restore class totals.** Clip \(\xi\) coordinatewise to \([-B/H,B/H]\), obtaining \(\xi^c\). Given the centers, the independent signs have subgaussian proxy at most \(4a^2M\ll_K H^{-2}\) at each coordinate. Integrating the resulting tail yields

\[
 \mathbb E\|\xi^c-\xi\|_\ell^2
 \ll_K WH^{-2}\exp(-c_K B^2).
\]

Let \(\Pi\) be weighted class averaging, the orthogonal projection to the class-constant vectors in the \(\ell\)-norm. Parseval bounds the expectation of the squared inner product of any \(\ell\)-unit vector with \((\cos(2\pi pt))_p\) by \(H/g\). This follows by writing cosine as the average of the two exponentials and applying the bound to each full-circle integral. Sum over an orthonormal basis of the range of \(\Pi\) and average over the independent signs. Then

\[
 \mathbb E\|\Pi\xi\|_\ell^2\le4a^2M Hd/g=o(WH^{-2}).
\]

Indeed, \(Hd/(gW)\ll Hn^{-\epsilon}\). Set \(\eta=(I-\Pi)\xi^c\) and \(w_p=\ell_p(1+\eta_p)\). The weighted class adjustments sum exactly to zero. Also \(|\eta_p|\le2B/H\), so the new weights are positive for large \(n\) and differ by at most \(2B\). Orthogonality gives

\[
 \|\eta-\xi\|_\ell^2
 =\|(I-\Pi)(\xi^c-\xi)\|_\ell^2+\|\Pi\xi\|_\ell^2.
\]

Apply the same sampling operator on \(F\) to this correction and divide by \(MT^2\). Since \(W^2/(MT^2)\asymp_K H^2\), the expected normalized sampled squared correction, multiplied by \(\mathbf1_F\), is \(O_K(\exp(-c_KB^2))+o(1)\).

**Select once.** Choose \(B\) so the last expectation is smaller than \(10^{-7}\) for large \(n\). With probability at least \(0.99-o(1)\), \(F\) holds, the normalized mean square of the correction is at most \(10^{-5}\), that of the raw noise is at most \(10^{-5}\), and the fractions of intersecting-center or excluded offsets are each at most \(1/16\). Here the intersecting-center condition removes the entire intervals of all centers within \(2\delta/n\) of another center. This is a union bound with Markov's inequality. In this realization, remove points where either error exceeds \(.03T\); each removal loses at most \(10^{-5}/.03^2\) of the offsets. More than half the offsets survive, with the desired amplitude. Their disjoint intervals give total measure at least \(\delta M/n>K n/(T^2H^2)\).

## Binary digit gate on a prime support

For primes \(p\le n\) with \(p^3>n\), take \(\ell_p=\log p\). The prime number theorem gives \(W\sim n\). Set \(L=\lfloor\tfrac12\log_2 n\rfloor\), \(T^2=2^{\lfloor L/2\rfloor}nH^4\), \(\tau=5/4\) and \(\alpha=1/6\). A gate with the required measure and translation stability can be chosen inside

\[
 \left\{t:\tfrac12 L<\sum_{r=1}^L\cos(2\pi 2^rt)<.51L\right\}.
\]

Use the stationary binary Markov chain with fair first bit and switch probability \(3/16\). Its entropy per transition exceeds \(11/16\) bits and its expected cosine of the represented real number is strictly between \(.501\) and \(.51\). The [exact rational certificate](check_binary_gate.py) bounds the cosine by truncating the binary word at twelve digits and using an alternating Taylor bound. For a sufficiently large fixed block length \(b\), the ergodic theorem applied to the finite-prefix cosine and to the switch counts gives a family of at least \(2^{2b/3}\) admissible words. Indeed, a set of words of probability approaching one has each word of probability at most \(2^{-(11/16-o(1))b}\). The block cosine mean is in a fixed interior subinterval of \((.5,.51)\), uniformly over the continuation: the last twelve places change the total by at most \(24\) and the other places have the same twelve-bit cosine bound. Concatenate admissible blocks up to the next block boundary past digit \(L+1\), and leave the tail free. The finitely many endpoint positions lost from complete blocks cost \(O(b)\) in the cosine sum.

The resulting gate is a union of equal dyadic intervals of length \(\asymp 2^{-L}\). Its measure is \(\gg 2^{-L/3}\gg n^{-1/6}\), and translating it by \(u\) changes the normalized measure in total variation by \(O(2^L|u|)\). Two arc exclusions of total length \(o(n^{-1/6})\), for example ones with polylogarithmically many arcs of length \(n^{-1}H^{O(1)}\), fit the hypothesis on \(E\). The conclusion puts the new weighted prime sum strictly inside the amplitude range \((T,\sqrt2 T)\). The theorem uses the prescribed partition one at a time, including a specified residue-class partition of allowed size.

## Rechecking the result

Run `python docs/attempts/class-mass-perturbations/check_binary_gate.py` in the toolkit checkout. It checks rational inequalities for the auxiliary digital gate, including the rational enclosure of \(\pi\). The finite Lean module and its example can be built with the toolkit verifier in Lean 4.36.0. The matrix probability, ergodic and asymptotic steps above are provided for mathematical inspection.
