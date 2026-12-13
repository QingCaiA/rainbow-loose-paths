# Four triangles in a loose path have quota threshold of order $k^{6/5}$

**QingCaiA · 13 December 2026**<br>
Research, proof development, formalization and writing with OpenAI Codex<br>
[Statement index](CLAIMS.md) · [Literature comparison](PRIORITY.md) · [Chinese summary](README.zh-CN.md) · [Reproduction](README.md#verification)

## 1. Problem and results

Write $T_m$ for the union of the triangles on $2i,2i+1,2i+2$ for $0\le i<m$. Thus $T_4$ has nine vertices. All three junctions are different. We use the actual [finite vertex set and adjacency predicate](Rainbow/Separation.lean) of the preceding work.

![Three and four triangles with their junctions highlighted](junctions.svg)

For a fixed finite simple graph $H$ and a positive integer $k$, let $g(H,k)$ be the least $N$ for which the following holds. For **every** $n\ge N$ and **every** ordered vector of $k$ nonnegative integers with sum $\binom n2$, some edge colouring of $K_n$ realizes those counts exactly and has no rainbow $H$. A copy is injective and need not be induced. All edges in one copy must be differently coloured, including edges in different blocks and components. If there is no such $N$, the threshold is infinite. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606#page=2). Throughout, the colours carry labels. We impose no properness condition.

**Theorem A** ([four_order](Rainbow/OrderFour.lean)). For a positive absolute integer $L$ and all sufficiently large $k$,

$$
 k^{6/5}/L < g(T_4,k) \le 201k^{6/5}.
$$

The same assertion holds with a graph-dependent $L$ for every fixed relabelling of $T_4$ followed by any finite sequence of isolated-vertex and leaf additions. A leaf can use any earlier vertex as parent. See [extension_order](Rainbow/Fringed.lean).

**Theorem B** ([marked](Rainbow/UpperPath.lean), [common and split_spines](Rainbow/Shared.lean)). At every $k\ge1$ and $n\ge 200k^{6/5}$ each vector has one realization with the following property. In every rainbow subgraph, all embedded copies of $T_3$ use **the same unordered edge** between their two junctions. This holds even if copies overlap, and is vacuous for fewer than two copies. In particular the same realization simultaneously avoids every $T_m$ with $m\ge4$. The bound $201k^{6/5}$ for the least threshold applies to every graph failing the stated common-edge condition.

The [seven-vertex result](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) gives $\Theta((k^4/\ln k)^{1/3})$ for $T_3$ and only that scale as a common upper bound for longer chains. The two consecutive copies of $T_3$ in $T_4$ have different middle edges. Thus adding just one triangle already defeats persistence of that order. More precisely, for each real $M\ge0$, eventually **simultaneously for all** $m\ge4$,

$$
 M g(T_m,k)<g(T_3,k).
$$

The proof of [drop](Rainbow/UpperPath.lean) uses $(k/\ln k)^{1/3}\ge\ln k$ eventually and checks the two labellings of $T_3$. The degree filter in [degree](Rainbow/Fringed.lean) gives degeneracy exactly two for every nonempty chain by taking the least remaining label and, for sharpness, the first triangle. Four is the first failure when extending the three-triangle formula along this sequence. There is no minimality assertion among arbitrary graphs. For $m\ge5$ the general linear lower bound of Wu and Yan and Theorem B leave a gap.

### What needs a new argument

Subgraph monotonicity gives the old upper bound immediately and goes the wrong way for a lower bound. The old three-triangle proof ends with one richly extendible junction. This does not give new junctions at both ends of two consecutive triangles. On the constructive side the [packet-width theorem](https://github.com/QingCaiA/rainbow-quota-packing/tree/65ba1bdd7866e1f1e13b2dc4117be87e38bd6e1b) concerns a restricted matrix of cross colours. Its lower bound obstructs that matrix form, with no implication that an arbitrary colouring contains a prescribed graph. We give a different realization for the upper bound and analyze *every* realization of a hard vector for the lower bound.

## 2. A nested construction

Let $e(s)=\binom s2$. Call a set $Y$ of vertices the hub. We maintain a colour $j$ and a mark $p(x)$ for each vertex outside $Y$ with two properties.

* Every rainbow triangle through $x\notin Y$ uses $p(x)$ on an edge incident with $x$.
* If a rainbow triangle contains two vertices of $Y$, their edge has colour $j$.

These are precisely [Mark](Rainbow/Mark.lean). At a common vertex of two edge-disjoint triangles in a rainbow copy the first condition would spend the mark twice. All junctions therefore belong to $Y$. In an embedded $T_3$ its middle edge costs $j$. Two different such edges are impossible in a single rainbow copy. In particular the second and third triangles of $T_4$ cannot both occur. The [direct proof for all lengths](Rainbow/Obstruct.lean) works on the original natural-number labels.

### Realizing the marks

Choose positive integers $u\ge v$. Inside $Y$ of size $u$ give all pairs meeting a fixed prefix of size $v$ colour $j$, at cost

$$
 J=e(v)+v(u-v).
$$

The remaining clique on $u-v$ vertices uses a plan of recursive monochromatic cuts. Each such plan has no rainbow cycle, since a cycle crossing a cut uses its colour twice. The hub alone has no rainbow triangle. In particular we did not need to charge $e(u)$ edges to $j$.

Now add outside vertices one at a time. Each new vertex $x$ takes a prefix $D_x$ of $Y$, of size $t$ either equal to $u$ or at most $v$. These prefixes decrease under inclusion in insertion order. Give the $t$ edges into $D_x$ colour $p(x)$ and all other edges to earlier vertices one colour $a_x$. The two colours may agree.

Consider the last vertex $x$ in a new rainbow triangle. Exactly one of its two partners lies in $D_x$. Its edge to this partner spends its mark. If the other partner is a previous outside vertex, that vertex also uses its mark to the first partner by nesting. If both partners are in $Y$, the prefix is proper and their edge has colour $j$. This proves both invariants. [stepMark and mass_step](Rainbow/Mark.lean) and [paint](Rainbow/Paint.lean) implement the induction, including the exact two contributions from the new row. The formal prefix is a set chosen inside the preceding set. No fixed linear order of $Y$ is needed.

### Paying the rows for arbitrary quotas

Take $k\ge1$, $r=\lceil k^{1/5}\rceil$, $u=r^4$, $v=r^3$, $N=4kr$. Thus $k\le r^5\le32k$. For $n\ge100kr$ put $x=n-u-4N$. Since $u\le32k$ we have $x\ge N$. First pay $J$ in one colour. This is possible by averaging since $J\le r^7$, $k r^7\le32k^2r^2<e(n)$. After that payment we want a cut plan on $u-v$ vertices and these rows in insertion order.

| Number of rows | Prefix size | Cost outside the prefix if $y$ outside vertices precede this row |
|---:|---:|---:|
| $x$ | $r^4$ | $y$ |
| $N$ | $r^3$ | $u+y-r^3$ |
| $N$ | $r^2$ | $u+y-r^2$ |
| $N$ | $r$ | $u+y-r$ |
| $N$ | $1$ | $u+y-1$ |

Pay the last column **in reverse order**, keeping all prefix payments outstanding. During the outer four batches $y\ge x\ge4k$. The remaining total is at least $e(y+1)+(y+1)u$, strictly more than $k(u+y-t)$, so one balance can meet this payment. During the first batch the remaining total is at least $e(y+1)+xu$. As $xu\ge4kr^5\ge k^2$, this exceeds $ky$, using $2ky\le k^2+y^2$. These bounds also cover zero-width remainders. [Payments](Rainbow/Payments.lean) keeps the outstanding payments in the induction rather than deducting them a second time.

For completeness, an account of capacity $C$ is ready if it can realize every vector totalling $C$. A batch of $N$ unit payments is ready. Given a ready account, one can add $m$ payments of width $t>0$ if $C\ge kt$. Indeed while any of them is outstanding some balance can pay $t$, after which the same argument continues. Now $C$ increases to $C+mt$. Starting at width one we can therefore add the batches of widths $r,r^2,r^3,r^4$ in that order, using $N\ge kr$. We end at capacity at least $k^2$. This also pays for adjoining the cut plan of size $u-v$ by successively peeling stars. The proof of this last fact is again $e(y+1)+k^2>ky$. Distribute the equal-width payments among the rows of their batch. These steps use [with_ready](Rainbow/Reserve.lean) and [stars](Rainbow/UpperCuts.lean). The [schedule](Rainbow/Schedule.lean) assembles them. The price $J$ and the room for the last batch are the two places where the fifth power enters.

Since $100kr\le200k^{6/5}$, rounding the starting order proves the upper bound. The construction makes no assumptions on $H$ and on the sizes of individual quotas.

## 3. Two extendible ends

Fix a finite vertex set $S$ of size $s$ and a symmetric colouring $c$. Write $xy$ for the edge and $c_{xy}$ for its colour. The diagonal will never be used. For a palette $B$ let $N_B(v)$ be the neighbours in $S$ joined to $v$ in that palette, and $m_B(S)=\sum_{v\in S}|N_B(v)|$. Mass counts ordered pairs. Individual caps throughout count unordered edges.

Call $v$ rich if for every set of at most 15 colours there is a rainbow triangle at $v$ avoiding them. Write $R$ for the rich vertices in $S$. A link consists of two triangles $yvz,ywx$, rainbow together, with $v,w\in R$. They share just $y$, since a second shared vertex would repeat a colour. [Joints](Rainbow/Joints.lean) gives these definitions.

A link supplies $T_4$. At $v$ forbid the six colours and the colours of its edges to the four other occupied vertices. After adding that triangle, forbid at $w$ the nine colours and the colours of its edges to the six other occupied vertices. Each step uses at most 15 exclusions, and excluding spoke colours excludes the associated vertices. In vertex order the copy has the form $a,t,v,z,y,x,w,s',u'$. [Nine](Rainbow/Nine.lean) verifies injectivity of the nine labels, the twelve edge colours and the undirected edge cover.

Suppose for a contradiction that there is no link. We obtain lists $F_u$ with at most 15 colours each, satisfying

$$
 \text{if } uvz \text{ is rainbow and }(u\notin R \text{ or }v\in R\text{ or }z\in R),
 \quad F_u\cap\{c_{uv},c_{uz},c_{vz}\}\ne\varnothing. \tag{1}
$$

For a nonrich vertex this follows from the definition. For a rich vertex $u$, take any rainbow triangle at $u$ with another rich vertex and list its three colours. Every other triangle of that kind must meet the list, or there is a link. Use the empty list if none exists. This is [barriers](Rainbow/Joints.lean). At a rich vertex triangles with both other vertices outside $R$ are **unrestricted**. Replacing (1) by an assumption on all triangles would remove the main difficulty.

## 4. Small edges at rich vertices when degrees are bounded

Here we give the finite estimate that permits two separate groups of rich vertices to be found. It needs only (1), with an arbitrary distinguished set $R\subseteq S$. Suppose all colours have cap $A$, colours in $B$ have cap $b$, and all $B$-degrees are at most $d$. Assume

$$
 1\le b\le d,\quad s\le A\le b^2,\qquad sAd\le(db)^2,\qquad s^2 b\le b^4.
$$

**Incidence lemma** ([lowIncidence](Rainbow/Low.lean)). Under these assumptions,

$$
 \sum_{v\in R}|N_B(v)|\le4000 db. \tag{2}
$$

Two elementary counts will be used. A sample is an ordered pair of vertices. Within a population of distinct samples assume that each coordinate takes any one value at most $d$ times. For two populations of sizes $m,n$ choose one coordinate from each, denoted by $x,y$ respectively. Each vertex has a list of at most $q$ colours.

**First count.** The number of pairs of samples with $x=y$ or with $c_{xy}$ listed at both is at most

$$
 md+nqt+mqr \quad\text{if } t>0,\quad 2Ad^2\le tr. \tag{3}
$$

The diagonal costs $md$. A colour listed by at most $t$ samples in the first population costs at most $t$ per mention in the second. There are at most $mq/t$ remaining colours, each accounting for at most $2Ad^2$ pairs. This is [mutualCost](Rainbow/Cost.lean). It also applies to vertex populations with multiplicity one.

**Second count.** Write a sample in the first population as $(x,p)$ and use a coordinate $w$ in the second. For $p\ne w$, the condition $c_{pw}\in F_x$ costs at most $s q(2A)d$ pairs. Fix $x$. At most $2qA$ ordered pairs $(p,w)$ qualify, each determining the first sample and allowing at most $d$ choices of the second. See [charge](Rainbow/ObserverPair.lean). The list can depend on the unused endpoint $x$.

### 4.1. One extra colour for each observer

Use the population $E$ of all ordered $B$-edges $(x,p)$ with $x\in R$. Both multiplicities are at most $d$. Fix $u\in S$. Enlarge $F_u$ by at most one colour to $G_u$ so that at most $200db$ samples of $E$ miss at both ends. Here $u$ hits $x$ if $u=x$ or $c_{ux}\in G_u$.

First discard edges coloured in $F_u$, at cost at most $30A$. If $c_{xp}=c_{ux}$ with $u\ne x$, then there are at most $d$ choices of $x$ and at most $b$ of $p$ for each. The other endpoint costs at most another $db$. For an unhit sample left over, (1) implies $c_{ux}=c_{up}$. Let $T$ be all samples with this equality, both endpoints different from $u$ and both spokes outside $F_u$. No condition on the sample colour is needed in defining $T$.

Take $(x,p),(x',p')$ in $T$. Except when $x=p'$ or $c_{xp'}$ is in one of

$$
 F_u\cup\{c_{up}\},\qquad F_u\cup\{c_{ux'}\},
$$

(1) at $u$ implies $c_{ux}=c_{up'}$. The distinguished endpoint $x$ makes (1) applicable. By the second count, applied in the two coordinate orders, and the diagonal bound, the exceptions number at most

$$
 |E|d+2s\cdot16\cdot 2Ad\le (100db)^2.
$$

Here $|E|\le s^2\le sA$. If $|T|>100db$, fix a first sample with at most $100db$ exceptions and add its spoke colour to the list. Otherwise keep the list. Including the first discards costs at most $100db+2db+30A\le200db$. This is [alignAt](Rainbow/Align.lean). Both the sample population and the extra list colour are chosen before the next orientation step.

### 4.2. Two samples force an impossible orientation

Use $G$ in place of $F$ in (1), which preserves it. Consider a population $U$ obtained by taking a subset of $E$, possibly reversing **all** its edges. Write each sample as $(x,p)$ and require $c_{xp}\notin G_x$. All first endpoints are in $R$, or all are outside $R$. Write $m=|U|$. We claim $m\le1300db$.

For a sample $(x,p)$ and one endpoint $w$ of a second sample exclude the following events.

* The observer $w$ misses both $x,p$.
* One of the pairs $x,w$ and $p,w$ coincides or is listed at both ends.
* $p\ne w$ and $c_{pw}\in G_x$.
* The small colour $c_{xp}$ reappears on $xw$ or $pw$, considering only proper edges.

The first event costs at most $200mdb$ by Section 4.1. Each test in the second event uses (3) with $q=16,t=db,r=2db$, costing at most $49mdb$. The third costs at most $32sAd$ by the second count, and the last at most $2mdb$ by the cap $b$ and the coordinate multiplicity. Thus at most $300mdb+32(db)^2$ ordered sample pairs fail this test. Use both endpoints of the second sample and interchange the samples, for four tests in total.

Suppose $(x,p),(w,z)$ pass all four. Consider the four cross pairs. Each of the four vertices lists at least one of its two cross edges, no cross edge is listed twice and all vertices are distinct. Thus each lists exactly one cross edge. If $c_{xw}\notin G_x$, then (1) at $x$ applies to $xwp$ by the common status of $x,w$. None of its colours is on $G_x$ and $c_{xp}$ differs from the other two. Hence $c_{xw}=c_{pw}$. The vertex $w$ must list $xw$, so it also lists $pw$, impossible. Interchange the samples to conclude that **both** $x,w$ must list $xw$, again impossible.

Consequently $m^2\le1200mdb+128(db)^2$, giving the claim. This is [meet and noClean](Rainbow/Conflict.lean) and [orient](Rainbow/Low.lean).

Finally use the inherited [double_bound](Rainbow/Double.lean) for edges listed at both ends, at cost at most $64b^2$. To see the bound, a colour mentioned at $l$ vertices has at most $\min(l^2,2b)$ such ordered edges. Multiplication by $s$ bounds this by $2b^2l$ using $s^2b\le b^4$ and splitting at $sl=b^2$. Sum over colours and handle $s=0$ separately. Cover all remaining samples by three populations. Keep the original orientation when the first end does not list the colour. Reverse the others and split according to membership of their new first end in $R$. Their total cost is at most $3900db$. This proves (2).

## 5. From mass to large rows

We record exactly the imported input needed at this step. With the same caps, let $b\le A$, $s\le A\le b^2$, $s^2b\le b^4$. Suppose $X\subseteq S$ contains no vertex with the following supply *inside* $X$. After any exclusion of at most 15 other vertices and 15 colours one can still find a rooted rainbow cycle of each requested length from 3 to 15. Then

$$
 m_B(X)\le Q b^2 + U A(1+\ln |X|). \tag{4}
$$

Use $\ln 0=0$ in bounds for the empty set. This is the existing [no_roots](Rainbow/Roots.lean) with both cap parameters set to $b$, $Q=$ `quadratic (rootRate 15)`, $U=$ `logarithmic (rootRate 15)`. It is used as an earlier theorem. [The earlier proof of the list estimate](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/PAPER.md) controls faulty spokes at a centre and among leaves of a monochromatic star. Grouping the remaining centres by dyadic star size costs a constant times $A$ per group. The present application uses the original equal-cap regime. No gate on triangles with two nonrich outer vertices is supplied by (4) at rich centres.

Assume $A(1+\ln s)\le 7b^2$ and no link. For any $T\subseteq S$ with all *internal* $B$-degrees at most $d$ apply (4) to $X=T\setminus R$. Indeed, taking length 3 with no excluded vertices would give richness in $S$. Restrict (1) to $T$ with distinguished set $T\cap R$, keeping the old lists. By (2) the remaining edges contribute at most $8000db$ to ordered mass, accounting for both directions. Consequently,

$$
 m_B(T)\le Kdb,\qquad K=Q+7U+8000.
$$

The hypotheses on $s$ in Section 4 still hold after restriction. To use maximum degree $400d$ in place of $d$ observe that $sA(400d)\le(400db)^2$. Thus for

$$
 H_B(d)=\{v\in S: |N_B(v)|>400d\}
$$

we get [forceMany](Rainbow/Forced.lean),

$$
  m_B(S)>400Kdb+2ps \quad\Longrightarrow\quad |H_B(d)|\ge p. \tag{5}
$$

Indeed, remove those vertices and pay at most $2s$ per removed vertex. This argument is conditional on the absence of a link.

## 6. Why two large populations cannot coexist

Here $b$ bounds both small palettes $B,D$, with the stronger cap $a\le b$ on $D$. As before $A\le b^2$. We first recall a local fact from [bridge_bad](Rainbow/Connect.lean). For $N=N_D(v)$, call $y\in N$ useful at level $h$ if, whenever at most $h$ vertices and $h$ colours are forbidden, there is an allowed $x\in N$ with $c_{vx},c_{yx}$ distinct and both allowed. The number of failures is at most

$$
 1+2(h+hb+b)+2hb.
$$

Here the cap $b$ suffices. Indeed assign each failure $y$ its two blocking sets. Exclude its forbidden vertices, leaves with forbidden spoke colours and neighbours of $y$ in colour $c_{vy}$. This costs at most $h+hb+b$ leaves per failure. For two distinct failures outside one another's exceptions their joining colour must be on both blocking lists, by testing the other leaf as the possible completion in each direction. A colour on $m$ lists contributes at most $\min(m^2,2A)\le2bm$ ordered pairs. Adding the diagonal and summing proves the assertion.

Every member of $H_B(b)$ or $H_D(b)$ is rich. Given 15 colours, discard at most $15b$ spokes in those colours and the failures at level 16. One leaf remains. Use its completion with the leaf itself and its spoke colour added to the exclusions. See [tallRich](Rainbow/Trade.lean).

Suppose there is no link. Use the **original** lists $F$ of (1). Fix $v\in H_D(b)$ and $w\in H_B(b)$. Call this pair exceptional if $v=w$ or $c_{vw}\in F_v\cap F_w$. For a nonexceptional pair one of the two lists misses the edge colour. Call this list $F_*$. For every rainbow triangle $vwy$ at least one of $c_{vy},c_{wy}$ belongs to $F_*$ by (1). We prove

$$
 |\{y\in N_D(v): y=w\text{ or } c_{wy}\ne c_{vy}\}|\le 200b. \tag{6}
$$

Let $P=F_*\cup\{c_{vw}\}$. Discard from $N_D(v)$ the failures at level four, at most $9+18b$, and leaves with $c_{vy}\in P$, at most $16b$. This also excludes $w$. Every remaining disagreement has $c_{wy}=i\in P$, by considering the three edges of $vwy$.

For fixed $i$, suppose the remaining group $Y_i$ has size $>8b$. Take $Z=N_B(w)$, of size $>16b$. In $Y_i\times Z$ discard the following pairs.

* For each $y$ discard $z=y,v$, $c_{yz}=c_{vy}$, and $c_{wz}\in\{c_{vy},i\}$. This costs at most $6b$ per row. For the last colour one uses $z\in Z$.
* For each $z$ discard $c_{yz}=c_{wz}$ at cost at most $b$ per column.
* Over the whole rectangle discard $c_{yz}=i$ at cost at most $2A$.

The sum is below the area by $A\le b^2$. A remaining pair gives a rainbow triangle $ywz$ avoiding $c_{vy}$. Usefulness gives a second triangle $yvx$ avoiding $w,y,z$ as completion vertices, and avoiding those first three colours and $c_{vy}$ on the two new edges. This is a link. The fixed-colour rectangle is inherited from [Collision](Rainbow/Collision.lean). The [new argument](Rainbow/Discord.lean) applies it separately to up to sixteen colours and requires richness at both remote vertices. Since $9+18b+16b+16\cdot8b\le200b$, (6) follows.

For fixed $v$ let $T$ consist of the nonexceptional $w$ in $H_B(b)$. For each fixed $y\in N_D(v)$ at most $a$ choices of $w$ can agree on its actual colour. Summing (6) gives

$$
 |T||N_D(v)|\le a|N_D(v)|+200b|T|,
$$

hence $|T|\le 2a$ as $|N_D(v)|>400b$.

**Crossing lemma** ([crossing](Rainbow/Trade.lean)). For positive $a,t$, if $A\le ta$, $|H_B(b)|\ge1000a$ and $|H_D(b)|\ge1000t$, a link exists. Otherwise choose populations of sizes $1000t$ and $1000a$ in that order. Each vertex of the first has at least $500a$ exceptional partners in the second. On the other hand (3) with multiplicity one, $q=15$, parameters $t,2a$, permits only

$$
 1000t+1000a\cdot15t+1000t\cdot15\cdot2a
 <1000t\cdot500a.
$$

The argument allows unequal populations and does not require them to be disjoint. It also does not require disjoint small palettes. The formal finite statement only asks for both caps on $D$, namely $b$ and $a$. It needs no comparison between those parameters if both bounds are supplied. It uses no assumption on $s$ beyond finiteness. The existence of one nonexceptional pair by itself would be insufficient.

## 7. The hard vector and the fifth power

Fix an integer $h\ge3$. Put $P=8(400K+2001+40h^3)$ with $K$ as in Section 5. Take a positive integer $r$ and any $k$ satisfying

$$
 Pr^5\le k,\qquad 2k\le r^6.
$$

Set $n=r^6$, $b=r^5$, $a=r^4$, $A=r^7$. Give $\lfloor k/4\rfloor$ labels quota $a$ each and a further $\lfloor k/2\rfloor-\lfloor k/4\rfloor$ labels quota $b$ each. These are $D$ and $B$ respectively. Split the remaining edges as evenly as possible among the other labels. The [integer allocation lemma](Rainbow/Quotas.lean) checks nonnegativity, the sum and the cap $\lfloor n^2/k\rfloor+1\le A$, using $k\ge2r^5$. An arbitrary enumeration of the edges realizes the vector before any avoidance condition is imposed ([any_budget](Rainbow/AnyBudget.lean)).

Work in an arbitrary realization of this one vector. For the forest extension, peel $h$ times, retaining vertices seeing more than $2h$ colours inside the current set. These are the layers of [Embed](Rainbow/Embed.lean). For either palette with cap $b'\in\{a,b\}$, the old [peel](Rainbow/Peel.lean) loses at most $40h^2(b')^2$ ordered edges per step. In brief the removed vertices have at most $2h$ incident colours per vertex, and there are at most $5hb'$ of them by counting vertex-colour incidences within their set and using $A\le (b')^2$. Each removed vertex costs at most $2hb'$ incidences in the palette, counted twice if necessary.

Let $S$ denote the last layer. Apply (5) with $d=b$ to the two palettes separately. For the smaller cap, $nAd=(da)^2=r^{18}$ and $n^2a=a^4=r^{16}$. For the larger cap the inequalities have slack. Also $A(1+\ln n)\le 7a^2$ by $\ln r\le r-1$. Both palettes have remaining ordered mass at least

$$
 2\lfloor k/4\rfloor b'-40h^3(b')^2.
$$

As $\lfloor k/4\rfloor\ge(400K+2001+40h^3)r^5$, these masses strictly exceed $400Kdb'+2p|S|$ with $p=1000r^4$ for $B$ and $p=1000r^3$ for $D$. In the absence of a link both required populations therefore exist. Since $r^4 r^3=A$, the crossing lemma gives a contradiction. This proves [forceAt](Rainbow/Forced.lean), independently of any template restriction.

For all sufficiently large $k$ take $r=\lfloor k^{1/5}/P\rfloor$. Then $Pr^5\le k$, $k\le(2P)^5r^5$ and eventually $r\ge 2(2P)^5$, so $2k\le r^6$. We also have $k^{6/5}\le (2P)^6r^6$. [Rounding and vector](Rainbow/OrderFour.lean) verify these inequalities, using $h=3$ for the bare chain. At the single order $r^6$ the constructed vector forces a rainbow $T_4$ in every realization. Thus **every** permissible starting order is strictly larger than $r^6$. This is the lower bound with $L=(2P)^6$. The upper construction gives a nonempty set of starts, hence a least one.

For a fixed forest extension on $X$, choose $h=2|X|+3$. [Place](Rainbow/Nine.lean) keeps all nine vertices in the last layer. Relabel the core and use [fringe_layers](Rainbow/Fringe.lean) to attach each new vertex one layer farther out. A new leaf has at most $|X|$ forbidden images and at most $2|X|$ used colours. Each of the former rules out at most one of the available colours at the parent. An isolated vertex just needs an unused image. [Fringed](Rainbow/Fringed.lean) checks the orientations and passes to undirected adjacency. Any avoiding realization for the core also avoids each extension, giving the stated upper bound. This last transfer uses an existing argument.

## 8. Scope of the method

The upper construction synchronizes **one edge** across every three-triangle subchain of one rainbow copy. The incidence lemma in Section 4 is a separate finite statement about local lists with a designated endpoint, valid even when there is no prior prohibition on chains. Its proof first enlarges a list using two samples, then compares two oriented samples. Formula (3) uses the actual multiplicities of both coordinate projections, so it applies both to edges sampled many times at each vertex and to the much smaller rectangle of candidate junctions. These lemmas can be tested in other incidence and rainbow-embedding problems without assuming that the host has a Gallai partition.

The precise point where the lower proof stops is Section 3. Excluding a five-triangle path does not give us a reason to exclude a link whose remote ends each have a fresh triangle. The use of (1) would then need a new proof. Neither the number of possible growth orders nor sufficiency of the shared-edge test is assumed. No asymptotic leading constant, classification of all cacti or resolution of the full degeneracy-two question is claimed.

[Sources, dates and limitations](PRIORITY.md) · [Proof and code provenance](NOTICE.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
