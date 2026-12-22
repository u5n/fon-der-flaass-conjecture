# Historical Note: The Original 1988 Fon-Der-Flaass Problem vs. the 2010 Asymptotic Formulation

This note documents the primary-source textual history of the Fon-Der-Flaass $(3,4)$-problem from D. G. Fon-Der-Flaass's 1988 paper through Alexander Razborov's 2010–2011 asymptotic reformulation and the two 2026 Lean 4 proofs. All Russian quotations, page citations, and formulas below were verified directly against the open-access scan of the 1988 original archived on Math-Net.Ru.

## Summary

Two distinct mathematical statements have circulated in the literature under related names:

1. **The original 1988 exact all-order problem** ([Section 1](#1-primary-source-record-of-fon-der-flaass-1988), pp. 546 and 550): On page 546, Fon-Der-Flaass states Turán's conjecture strictly in its **exact finite form** $f(n) = \varphi(n)$ for **every integer $n$**, giving the explicit three-residue piecewise polynomial formula for $\varphi(n)$ across $n = 3k$, $3k+1$, and $3k+2$. On page 550, he asks whether the gap between his elementary lower bound ($\sim \frac{1}{14}n^3$) and $\varphi(n)$ ($\sim \frac{2}{27}n^3$) suffices to construct a counterexample to Turán's conjecture via his oriented-graph construction $G(\Gamma)$. Ruling out every counterexample to $f(n) = \varphi(n)$ in this family is equivalent to proving the **exact all-order inequality** $\lvert E(G(\Gamma)) \rvert \ge \varphi(n)$ for every integer $n \ge 0$ and every $\vec{C}_4$-free oriented graph $\Gamma$ on $n$ vertices.
2. **The 2010–2011 asymptotic formulation ("Fon-der-Flaass conjecture", Conjecture 2)** ([Section 2](#2-renaming-and-asymptotic-reformulation-from-2010-to-2026), pp. 3–4 and 12): Working in the limit theory of flag algebras, Razborov translated Fon-Der-Flaass's leading-order comparison into an **asymptotic edge-density conjecture**, $`\pi_{\mathrm{FDF}}(\rho_3) \ge 4/9`$ (equivalently, $`\lvert E(G(\Gamma)) \rvert / \binom{n}{3} \ge \frac{4}{9}(1 - o(1))`$ as $n \to \infty$), explicitly noting in Footnote 1 (p. 4) that the original 1988 question had been phrased in terms of constructing a counterexample to Turán's conjecture.

This historical shift explains the exact relationship between the two independent 2026 formalizations:

* **Bettens (24 November 2026, [`doi:10.5281/zenodo.24508905`](https://doi.org/10.5281/zenodo.24508905))** proved **Razborov's 2010–2011 asymptotic conjecture** ($`\lvert E(G(\Gamma)) \rvert / \binom{n}{3} \ge \frac{4}{9} - o(1)`$), ruling out *asymptotic* counterexamples with edge density strictly below $4/9$. Applying that asymptotic theorem to uniform independent blow-ups yields the finite inequality $`2\lvert\mathrm{FDF}(\Gamma)\rvert + M \le \frac{5}{27}N^3`$ at every order $N$ (where $M$ is the arc count), which already implies the exact bound at $N = 3k$ when $M \ge 3k^2 - 1$ while leaving an explicit residual in sparser or non-divisible regimes; retaining the strict margins in Bettens's certificates reduces the universal allowance to $O(N)$ triples ([Section 3](#3-finite-consequences-of-the-asymptotic-theorem-and-residual-gaps) and [`docs/bettens-comparison.md`](bettens-comparison.md)).
* **This repository (Huang, December 2026, [`doi:10.5281/zenodo.25297850`](https://doi.org/10.5281/zenodo.25297850))** determines the **exact finite bound** $\lvert E(G(\Gamma)) \rvert \ge \varphi(n)$ (with attainment) at **every integer order $n \ge 0$** across all three residue classes on page 546 of Fon-Der-Flaass (1988), establishes finite stability and extremal classification results (including sharp one- and two-triple obstructions), and provides a unified combinatorial proof formalized in Lean 4.

> [!NOTE]
> **Scope boundary:** Both results apply strictly to the Fon-Der-Flaass class of $(3,4)$-graphs arising from $\vec{C}_4$-free oriented graphs. Turán's general 1941 $(3,4)$-problem for arbitrary $3$-uniform hypergraphs remains open.

---

## 1. Primary-Source Record of Fon-Der-Flaass (1988)

### Bibliographic data and permanent archival links

* **Russian original:** Д. Г. Фон-Дер-Флаасс (D. G. Fon-Der-Flaass), *Об одном способе построения (3, 4)-графов* (*Ob odnom sposobe postroeniya (3, 4)-grafov*), *Математические заметки* (*Matematicheskie Zametki*), Vol. 44, No. 4 (1988), pp. 546–550. Received 23 February 1987 (*Институт математики СО АН СССР*, *Поступило 23.02.87*, p. 550).
  * Permanent Math-Net.Ru record (Russian): [`https://www.mathnet.ru/rus/mzm4244`](https://www.mathnet.ru/rus/mzm4244) (canonical page: [`archive.phtml?wshow=paper&jrnid=mzm&paperid=4244&option_lang=rus`](https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=mzm&paperid=4244&option_lang=rus))
  * Permanent Math-Net.Ru record (English metadata): [`https://www.mathnet.ru/eng/mzm4244`](https://www.mathnet.ru/eng/mzm4244) (canonical page: [`archive.phtml?wshow=paper&jrnid=mzm&paperid=4244&option_lang=eng`](https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=mzm&paperid=4244&option_lang=eng))
  * Permanent Math-Net.Ru open-access full-text PDF endpoint: [`https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=4244&what=fullt&option_lang=rus`](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=4244&what=fullt&option_lang=rus) (Math-Net.Ru resolves this permanent endpoint to a short-lived session URL `/links/<token>/mzm4244.pdf`; verified 5-page PDF scan, 389,483 bytes, SHA-256 `7670308e7835ada4261542ca6334b9b7f4c5d5fd26d660d9f324b7b028fc808d`).
* **English translation:** D. G. Fon-Der-Flaass, *Method for construction of (3, 4)-graphs*, *Mathematical Notes of the Academy of Sciences of the USSR*, Vol. 44, No. 4 (1988), pp. 781–783, DOI [`10.1007/BF01158925`](https://doi.org/10.1007/BF01158925).

*(Bibliographic orthography note: the printed 1988 Russian journal heading on p. 546 spells the surname «Д. Г. Фон-Дер-Флаасс» with double «с»; Math-Net.Ru's database metadata drops one letter as «Фон-Дер-Флаас» / «Fon-Der-Flaas».)*

### Page 546: Exact all-order statement of Turán's conjecture

The paper opens directly with exact integer edge counts across all three residue classes modulo $3$, without defining asymptotic edge density anywhere in the five-page article. Verbatim Russian text from *Mat. Zametki* 44:4 (1988), p. 546:

> Мы называем 3-однородный гиперграф $G = (V, E)$ *(3, 4)-графом*, если для любого 4-элементного подмножества $X \subseteq V$ найдется такое ребро $e \in E$, что $e \subset X$. Пусть $f(n)$ — наименьшее количество ребер в $(3, 4)$-графе с $n$ вершинами. Гипотеза Турана [1] состоит в том, что $f(n) = \varphi(n)$, где
>
> ```math
> \varphi(n) = \begin{cases}
> (2k - 1)(k - 1)k & \text{при } n = 3k, \\
> (2k - 1)k^2 & \text{при } n = 3k + 1, \\
> (2k + 1)k^2 & \text{при } n = 3k + 2.
> \end{cases}
> ```
>
> В [1] А. В. Косточка построил семейство неизоморфных $(3, 4)$-графов с $\varphi(n)$ ребрами. Мы опишем конструкцию, с помощью которой могут быть построены все графы этого семейства.

Faithful English translation:

> We call a $3$-uniform hypergraph $G = (V, E)$ a *(3, 4)-graph* if for every $4$-element subset $X \subseteq V$ there exists an edge $e \in E$ such that $e \subset X$. Let $f(n)$ be the minimum number of edges in a $(3,4)$-graph on $n$ vertices. **Turán's conjecture [1] states that $f(n) = \varphi(n)$**, where $\varphi(n)$ is given by the three exact formulas above (citing Kostochka, *Combinatorica* **2** (1982), no. 2, 187–192 as [1]). In [1], A. V. Kostochka constructed a family of nonisomorphic $(3,4)$-graphs with $\varphi(n)$ edges. We describe a construction by means of which all graphs of this family can be built.

These three exact expressions — $(2k-1)(k-1)k$, $(2k-1)k^2$, and $(2k+1)k^2$ — are **identical term for term** to the exact lower bounds established for every integer $N \ge 0$ in Theorem 1.1 of the present repository (`FonDerFlaassV2.turan34_exact_all_N` in [`lean/FonDerFlaassV2/Main.lean`](../lean/FonDerFlaassV2/Main.lean)).

### Pages 546–550: Construction, exact tripartite theorem, and closing question

* **Section 1 (pp. 546–547):** For an oriented graph $\Gamma = (V, E')$ without loops, multiple arcs, or antiparallel pairs, Fon-Der-Flaass defines the $3$-graph $G(\Gamma) = (V, E)$ by declaring $\{a,b,c\} \subseteq V$ an edge if **(T1)** $(b,a),(c,a) \in E'$ (a vertex of in-degree $2$) or **(T2)** $\{a,b,c\}$ spans at most one arc in $E'$. (Under arc reversal $`\Gamma^{\mathrm{op}}`$, this coincides identically with our complementary $(3,4)$-graph $`\mathcal{H}(\Gamma) = \binom{V}{3} \setminus \mathrm{FDF}(\Gamma)`$.) **Theorem 1** (p. 546) proves that $G(\Gamma)$ is a $(3,4)$-graph if and only if $\Gamma$ has no induced directed $4$-cycle $\vec{C}_4$. **Lemma 1** (p. 547) proves the exact identity

  ```math
  \lvert E \rvert = \sum_{i=1}^{n} \left( \binom{a_i}{2} + \frac{1}{3}\binom{b_i}{2} \right) + \frac{2}{3}m \ge \sum_{i=1}^{n} \left( \binom{a_i}{2} + \frac{1}{3}\binom{b_i}{2} \right),
  ```

  where $a_i$ is the in-degree of vertex $i$ in $\Gamma$, $b_i$ is its degree in the undirected complement $\bar{\Gamma}$, and $m$ is the number of triples spanning exactly one arc (with $m = 0$ if and only if $\bar{\Gamma}$ is a disjoint union of cliques, i.e., the shadow of $\Gamma$ is complete multipartite).
* **Section 2, Theorem 2 (pp. 547–550):** For $n = 3k$ and $\bar{\Gamma}$ equal to the disjoint union of three cliques of size $k$, Fon-Der-Flaass proves the **exact finite lower bound** $\lvert E(G(\Gamma)) \rvert \ge \varphi(n)$ and proves that equality holds if and only if $G(\Gamma)$ is isomorphic to one of Kostochka's graphs (via the self-conjugate Ferrers staircase diagram on p. 549, formalized in our [`BalancedRepresentation.lean`](../lean/FonDerFlaassV2/BalancedRepresentation.lean)).
* **Section 3, Concluding Remark (p. 550):** Using only Lemma 1 and the global identity $\sum_{i=1}^{n} (2a_i + b_i) = n(n-1)$ (which drops both $\frac{2}{3}m$ and the $\vec{C}_4$-free hypothesis), Fon-Der-Flaass evaluates the quadratic relaxation minimum and poses his open question. Verbatim Russian text from p. 550:

> **3. Заключительные замечание.** Пусть $\Gamma$ — орграф порядка $n$ и числа $a_i, b_i$ определены как в п. 1. Они удовлетворяют условию
>
> ```math
> \sum_{i=1}^{n} (2a_i + b_i) = n(n - 1).
> ```
>
> При этом условии минимум выражения $\sum_{i=1}^{n} \left(\binom{a_i}{2} + \frac{1}{3}\binom{b_i}{2}\right)$ из леммы 1 достигается при
>
> ```math
> a_i = \frac{2}{7}n - \frac{3}{14}, \qquad b_i = \frac{3}{7}n - \frac{4}{7}
> ```
>
> и возрастает с ростом $n$ как $\frac{1}{14}n^3$. Функция же $\varphi(n)$ возрастает как $\frac{2}{27}n^3 > \frac{1}{14}n^3$. **Остается неясным, достаточен ли такой зазор для построения на этом пути контрпримера к гипотезе Турана.**

Faithful English translation:

> **3. Concluding remark.** Let $\Gamma$ be an oriented graph of order $n$ and let the numbers $a_i, b_i$ be defined as in Section 1. They satisfy $\sum_{i=1}^{n}(2a_i + b_i) = n(n-1)$. Under this condition, the minimum of $\sum_{i=1}^{n} (\binom{a_i}{2} + \frac{1}{3}\binom{b_i}{2})$ from Lemma 1 is attained at $a_i = \frac{2}{7}n - \frac{3}{14}$, $b_i = \frac{3}{7}n - \frac{4}{7}$, and grows with $n$ like $\frac{1}{14}n^3$ (explicitly $`\frac{1}{14}n^3 - \frac{5}{14}n^2 + \frac{47}{168}n`$). The function $\varphi(n)$, on the other hand, grows like $\frac{2}{27}n^3 > \frac{1}{14}n^3$. **It remains unclear whether this gap is sufficient for constructing along this path a counterexample to Turán's conjecture.**

Because "Turán's conjecture" (*гипотеза Турана*) is defined explicitly on **page 546** as the **exact finite equality $f(n) = \varphi(n)$ for all $n$**, any finite $\vec{C}_4$-free oriented graph $\Gamma$ of any order $n$ with $\lvert E(G(\Gamma)) \rvert < \varphi(n)$ would constitute a counterexample constructed along this path. Consequently, ruling out all finite and asymptotic counterexamples to Turán's conjecture along this path requires proving

```math
\lvert E(G(\Gamma)) \rvert \ge \varphi(n) \qquad \text{for every integer } n \ge 0 \text{ and every } \vec{C}_4\text{-free oriented graph } \Gamma \text{ on } n \text{ vertices.}
```

---

## 2. Renaming and Asymptotic Reformulation from 2010 to 2026

1. **Razborov (2010/2011)** — *On the Fon-der-Flaass Interpretation of Extremal Examples for Turán's (3, 4)-problem*, [`arXiv:1008.4707`](https://arxiv.org/abs/1008.4707) (27 August 2010), published in *Trudy Mat. Inst. Steklova* **274** (2011), 269–290 / *Proc. Steklov Inst. Math.* **274** (2011), no. 1, 247–266, DOI [`10.1134/S0081543811060150`](https://doi.org/10.1134/S0081543811060150):
   * Working in the limit formalism of flag algebras (where the target of Turán's $(3,4)$-problem is the asymptotic density $`\pi_{\min}(I_4^3) = \lim_{n \to \infty} \mathrm{ex}_{\min}(n; I_4^3)/\binom{n}{3}`$), Razborov restated Fon-Der-Flaass's $\frac{1}{14}n^3$ bound as edge density at least $`\frac{3}{7}(1 - o(1))`$ (p. 3) and introduced the name **"Fon-der-Flaass conjecture"** on page 4 (stated formally on p. 12 as **Conjecture 2**: $`\pi_{\mathrm{FDF}}(\rho_3) \ge 4/9`$):
     > "The question of improving the latter bound to its conjectured optimal value $`\ge 4/9(1 - o(1))`$, that we refer to as Fon-der-Flaass conjecture¹, is still open, and this is precisely the question that motivated our paper."
   * In **Footnote 1 (p. 4)**, Razborov candidly recorded that this asymptotic formulation departed from the wording of [FdF88]:
     > "in [FdF88] it was actually asked in more elusive form: it remains unclear if this gap suffices for constructing in this way a counterexample to Turán's conjecture."
   * Razborov unconditionally proved the asymptotic bound $`\pi_{\mathrm{FDF}}(\rho_3) \ge \frac{7}{16}`$ (Theorem 2.2) and proved $`\pi_{\mathrm{FDF}}(\rho_3) \ge \frac{4}{9}`$ under complete-multipartite or dense-shadow ($\rho \ge \frac{2}{3} - \varepsilon$) hypotheses (Theorem 2.3).
2. **Phan (2025)** — *A simple proof that the edge density of Fon-der-Flaass (3, 4)-graph is ≥ 7/16 (1 − o(1))*, [`arXiv:2507.17666`](https://arxiv.org/abs/2507.17666) (23 July 2025):
   * Adopted the asymptotic edge-density setting and gave an elementary Lagrangian proof of the $`\frac{7}{16}(1 - o(1))`$ lower bound without flag algebras.
3. **Bettens (November 2026)** — *The Minimum Asymptotic Edge Density of Fon-der-Flaass (3, 4)-Graphs is 4/9: Settling a 1988 Problem*, Zenodo preprint, 24 November 2026 ([`doi:10.5281/zenodo.24508905`](https://doi.org/10.5281/zenodo.24508905)):
   * Explicitly stated Razborov's asymptotic Conjecture 2 as **Conjecture 1.1** (p. 2: "For every $`\vec{C}_4`$-free oriented graph $\Gamma$ on $n$ vertices, the edge density of $\mathrm{FDF}(\Gamma)$ is at least $`4/9 - o(1)`$ as $n \to \infty$") and proved it via oriented flag algebras, exact rational SDP certificates, a 207-piece rational bridge inequality, and a Lean 4 formalization (`FdF.Bridge.fdf_conjecture`: for every $`\varepsilon \in \mathbb{Q}_{>0}`$, there exists $N$ such that every admissible graph of order $n \ge N$ satisfies $\rho(G) \le 5/9 + \varepsilon$).

---

## 3. Finite Consequences of the Asymptotic Theorem and Residual Gaps

The exact piecewise polynomial $\varphi(N)$ from Fon-Der-Flaass (1988, p. 546) expands across the three residue classes modulo $3$ as follows:

| Order $N$ | Exact $\varphi(N)$ (1988, p. 546) | Polynomial expansion in $N$ | Exact density deficit $\frac{4}{9} - \frac{\varphi(N)}{\binom{N}{3}}$ |
|---|---|---|---|
| $3k$ | $(2k - 1)(k - 1)k$ | $\frac{2}{27}N^3 - \frac{1}{3}N^2 + \frac{1}{3}N$ | $\frac{2(3N - 5)}{9(N - 1)(N - 2)}$ |
| $3k + 1$ | $(2k - 1)k^2$ | $\frac{2}{27}N^3 - \frac{1}{3}N^2 + \frac{4}{9}N - \frac{5}{27}$ | $\frac{2(3N - 5)}{9N(N - 2)}$ |
| $3k + 2$ | $(2k + 1)k^2$ | $\frac{2}{27}N^3 - \frac{1}{3}N^2 + \frac{4}{9}N - \frac{4}{27}$ | $\frac{2(3N - 2)}{9N(N - 1)}$ |

In all three residue classes,

```math
\varphi(N) = \frac{2}{27}N^3 - \frac{1}{3}N^2 + O(N),
\qquad
\frac{\varphi(N)}{\binom{N}{3}} = \frac{4}{9} - \frac{2}{3N} + O(N^{-2}).
```

Let $F = \lvert\mathrm{FDF}(\Gamma)\rvert$, let $M$ be the number of arcs of $\Gamma$, and let $B_N = 2(\binom{N}{3} - \varphi(N))$.

### Uniform independent blow-ups

Because the class of $\vec{C}_4$-free oriented graphs is closed under independent blow-ups (pullbacks), any asymptotic density theorem $\limsup \lvert\mathrm{FDF}\rvert / \binom{m}{3} \le 5/9$ has an exact finite consequence at every order $N$. Replace each vertex of $\Gamma$ by $k$ independent twins, preserving every arc between corresponding classes. The resulting graph $\Gamma[k]$ remains induced-$`\vec{C}_4`$-free. Triples using three original vertices contribute $k^3 F$, and each original arc $u \to v$ contributes $k\binom{k}{2}$ additional triples using two copies of its tail $u$ and one copy of its head $v$ (forming an in-star in $\mathrm{FDF}$, whereas two copies of the head yield out-degree $2$ and are excluded). Hence

```math
\lvert\mathrm{FDF}(\Gamma[k])\rvert = k^3 F + M k \binom{k}{2}.
```

Applying Bettens's asymptotic theorem to $\Gamma[k]$ and letting $k \to \infty$ gives the universal finite inequality

```math
2F + M \le \frac{5}{27} N^3
```

at every order $N \ge 0$ (the same weighted Lagrangian appears in Phan's 2025 treatment of the $7/16$ bound). Setting $\Delta = \lfloor N^2/3 \rfloor - M$, the signed difference between this upper bound on $2F$ and the exact target $B_N$ is

```math
\frac{5}{27}N^3 - M - B_N = \begin{cases}
\Delta, & N \equiv 0 \pmod{3}, \\
\Delta + (6N - 1)/27, & N \equiv 1 \pmod{3}, \\
\Delta + (6N + 1)/27, & N \equiv 2 \pmod{3}.
\end{cases}
```

Because both $2F$ and $B_N$ are even integers, a residual strictly below $2$ suffices to imply $2F \le B_N$. Thus:

* **At $N = 3k$ in the dense regime ($M \ge 3k^2 - 1$):** the uniform blow-up inequality already implies the exact upper bound $2F \le B_{3k}$ (while our Proposition 9.2 proves $2F \le B_N$ across all three residue classes for $M \ge \lfloor N^2/3 \rfloor$ without assuming $\vec{C}_4$-freeness and characterizes equality).
* **In non-divisible dense orders ($N = 3k+1, 3k+2$ at $M = \lfloor N^2/3 \rfloor$):** the uniform blow-up inequality leaves a linear allowance of $\lfloor (6N \mp 1)/54 \rfloor$ triples.
* **In sparser shadows ($M < N^2/3$):** the scalar comparison $2F + M \le \frac{5}{27}N^3$ leaves an allowance of $\frac{1}{3}N^2 - M + O(N)$ in doubled counts (for example, $N^2/12 + O(N)$ in doubled counts at $M = N^2/4$).

### Direct density comparisons and certificate margins

For a fixed density lower bound $\lvert E(G(\Gamma)) \rvert / \binom{N}{3} \ge \frac{4}{9} - \frac{C}{N}$ applied directly at order $N$, multiplying by $\binom{N}{3}$ and subtracting from $\varphi(N)$ yields

```math
\varphi(N) - \left(\frac{4}{9} - \frac{C}{N}\right)\binom{N}{3}
= \left(\frac{C}{6} - \frac{1}{9}\right) N^2 + O(N),
```

which falls quadratically below $\varphi(N)$ whenever $C > 2/3$. That calculation applies strictly to a fixed direct estimate of that form: blow-ups and stronger intermediate inequalities yield substantially sharper finite consequences. In particular, as derived in [`docs/bettens-comparison.md`](bettens-comparison.md), retaining the strict margins already present in Bettens's archived order-six and 207-piece bridge certificates yields

```math
2F \le \frac{5}{27}N^3 - \frac{1}{3}N^2 + 42N
```

for every order $N$, which already recovers the optimal leading density correction $2/(3N)$ while leaving a linear $O(N)$ allowance in the finite triple count.

### What the exact theorem and structural results add

Our Theorem 1.1 establishes the exact integer inequality $\lvert E(G(\Gamma)) \rvert \ge \varphi(N)$ at every order $N \ge 0$ across all three residue classes, together with attainment by balanced cyclic orientations. The structural theorems in Section 9 further classify equality in the dense and complete-multipartite regimes—including sharp single-triple and two-triple obstructions on the excluded complete tripartite shadows $(1,1,-2)$ and $(2,-2,-2)$—via a unified combinatorial proof formalized in Lean 4 without flag algebras or SDP certificates.

---

## 4. Comparison of Problem Formulations and Resolution Status

| Problem statement | Source | What it rules out | Status and resolution |
|---|---|---|---|
| **Turán's general $(3,4)$-problem** ($f(N) = \varphi(N)$ for all $N$; $`\pi_{\min}(I_4^3) = 4/9`$) | Turán (1941, 1961) | Counterexamples among *all* $(3,4)$-graphs | **Open** |
| **Razborov's asymptotic Fon-Der-Flaass conjecture** ($`\pi_{\mathrm{FDF}}(\rho_3) \ge 4/9`$, i.e., density at least $`\frac{4}{9} - o(1)`$) | Razborov (2010 `arXiv:1008.4707`, Conjecture 2; 2011) | Asymptotic FDF counterexamples with density $< 4/9$ (and implies $2F + M \le \frac{5}{27}N^3$ via uniform blow-ups) | **Proved** by Bettens (Nov 2026, flag-algebra SDP + Lean 4); also recovered as an immediate corollary of Huang (Dec 2026) |
| **Original 1988 exact Fon-Der-Flaass problem** ($\lvert E(G(\Gamma)) \rvert \ge \varphi(N)$ for every $N \ge 0$, across $3k, 3k+1, 3k+2$) | Fon-Der-Flaass (1988, *Mat. Zametki* 44:4, pp. 546 & 550) | **All** counterexamples — finite or asymptotic — to Turán's exact conjecture $f(N) = \varphi(N)$ in the FDF class | **Exact all-order bound, attainment, and finite structural classification proved** by Huang (Dec 2026, unified combinatorial proof + zero-`native_decide` Lean 4 formalization) |

---

## 5. Primary References

1. **P. Turán (1941):** *Egy gráfelméleti szélsőértékfeladatról* (German summary: *Eine Extremalaufgabe aus der Graphentheorie*), *Mat. Fiz. Lapok* **48** (1941), 436–452; see also *Research problems*, *Magyar Tud. Akad. Mat. Kutató Int. Közl.* **6** (1961), 417–423.
2. **A. V. Kostochka (1982):** *A class of constructions for Turán's (3, 4)-problem*, *Combinatorica* **2** (1982), no. 2, 187–192.
3. **W. G. Brown (1983):** *On an open problem of Paul Turán concerning 3-graphs*, in *Studies in Pure Mathematics: To the Memory of Paul Turán*, Birkhäuser, Basel, 1983, pp. 91–93.
4. **D. G. Fon-Der-Flaass (1988):** *Об одном способе построения (3, 4)-графов*, *Матем. заметки* **44** (1988), № 4, 546–550 ([Math-Net.Ru RUS](https://www.mathnet.ru/rus/mzm4244) · [Math-Net.Ru ENG](https://www.mathnet.ru/eng/mzm4244) · [Open-access PDF endpoint](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=4244&what=fullt&option_lang=rus)); English transl., *Method for construction of (3, 4)-graphs*, *Math. Notes* **44** (1988), no. 4, 781–783 ([DOI `10.1007/BF01158925`](https://doi.org/10.1007/BF01158925)).
5. **A. A. Razborov (2010/2011):** *On the Fon-der-Flaass interpretation of extremal examples for Turán's (3, 4)-problem*, [`arXiv:1008.4707`](https://arxiv.org/abs/1008.4707) (27 August 2010); *Trudy Mat. Inst. Steklova* **274** (2011), 269–290; English transl., *Proc. Steklov Inst. Math.* **274** (2011), no. 1, 247–266 ([DOI `10.1134/S0081543811060150`](https://doi.org/10.1134/S0081543811060150)).
6. **V. Phan (2025):** *A simple proof that the edge density of Fon-der-Flaass (3, 4)-graph is ≥ 7/16 (1 − o(1))*, [`arXiv:2507.17666`](https://arxiv.org/abs/2507.17666) (23 July 2025).
7. **F. Bettens (2026):** *The minimum asymptotic edge density of Fon-der-Flaass (3, 4)-graphs is 4/9: settling a 1988 problem*, Zenodo preprint, 24 November 2026 ([DOI `10.5281/zenodo.24508905`](https://doi.org/10.5281/zenodo.24508905)). See [`docs/bettens-comparison.md`](bettens-comparison.md) for primary-source verification details.
8. **H. Huang (2026):** *Exact Fon-Der-Flaass Bounds at Every Order: Attainment, Stability, and Extremal Structure*, Zenodo concept DOI [`10.5281/zenodo.25297850`](https://doi.org/10.5281/zenodo.25297850), Hexagon [`2612.03388`](https://hexagonmath.org/2612.03388), and this repository.
