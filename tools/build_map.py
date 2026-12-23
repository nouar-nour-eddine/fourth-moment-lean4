"""Build the correspondence map between the fourth-moment paper and its Lean formalization.

    python3 -I -B build_map.py REPO COMMIT > CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO COMMIT --aux fourth_moment.aux > CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO COMMIT --doi DOI > CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO HEAD --out CORRESPONDENCE_MAP.md
    python3 -I -B build_map.py REPO --check CORRESPONDENCE_MAP.md

REPO is a checkout of the formalization, COMMIT the full hash of the commit whose Lean files
are in REPO (used in the links). The word HEAD in its place stands for the commit that is
checked out in REPO; its hash is read from the files of `.git`. `--doi` gives the DOI under
which that version is archived, for versions after 0.1.0. `--out FILE` writes the map to FILE
in UTF-8 instead of the standard output; use it where the shell would change the encoding of
redirected output. With `--check` the hash and the DOI are read from the map itself.
The Lean files are read as text; nothing is built or executed.

The script follows the source: the version number, the toolchain, the theorems under
`HeathBrownPrimitiveBound` and the comments with section numbers of an earlier numbering are
reported as they are found in REPO.

Every Lean statement, line number and link in the output is taken from the source by declaration
name, so the map cannot drift from the source without `--check` failing. The text on the paper's
side and the reading notes are written by hand, below. With `--aux`, the numbers of the paper's
results and equations used below are compared with the paper's .aux file.
"""
import glob
import hashlib
import os
import re
import sys

GITHUB = 'https://github.com/nouar-nour-eddine/fourth-moment-lean4'
PAPER_DOI = '10.5281/zenodo.25109588'
LEAN_DOI = '10.5281/zenodo.25427026'
# SHA-256 over the eleven Lean files of version 0.1.0 (see Source.digest)
V010_DIGEST = '2c9d42f92636df670cbc7451ea0df2cffac433ba9045a3eac2cd5d23a3a49c03'

# ---------------------------------------------------------------------------------------------
# Reading the Lean source
# ---------------------------------------------------------------------------------------------

DECL = re.compile(r"^(?:private\s+)?(?:noncomputable\s+)?(theorem|lemma|def)\s+([A-Za-z0-9_']+)")


class Source:
    def __init__(self, repo):
        self.files = {}
        self.where = {}
        # the build enforces the axioms only if the check file exists and the workflow runs it
        self.axiom_check = False
        check = os.path.join(repo, 'AxiomCheck.lean')
        flow = os.path.join(repo, '.github', 'workflows', 'lean.yml')
        if os.path.exists(check) and os.path.exists(flow):
            self.axiom_check = 'AxiomCheck.lean' in open(flow, encoding='utf-8').read()
        lakefile = open(os.path.join(repo, 'lakefile.toml'), encoding='utf-8').read()
        self.version = re.search(r'^version\s*=\s*"([^"]+)"', lakefile, re.M).group(1)
        self.mathlib = re.search(r'^rev\s*=\s*"([^"]+)"', lakefile, re.M).group(1)
        self.toolchain = open(os.path.join(repo, 'lean-toolchain'), encoding='utf-8').read().strip()
        digest = hashlib.sha256()
        for path in [os.path.join(repo, 'FourthMomentZ.lean')] + \
                sorted(glob.glob(os.path.join(repo, 'FourthMomentZ', '*.lean'))):
            data = open(path, 'rb').read().replace(b'\r\n', b'\n')     # the same on every system
            digest.update(os.path.basename(path).encode() + b'\0' + data + b'\0')
        self.digest = digest.hexdigest()
        for path in sorted(glob.glob(os.path.join(repo, 'FourthMomentZ', '*.lean'))):
            rel = 'FourthMomentZ/' + os.path.basename(path)
            lines = open(path, encoding='utf-8').read().split('\n')
            self.files[rel] = lines
            for i, line in enumerate(lines):
                m = DECL.match(line)
                if m:
                    self.where.setdefault(m.group(2), []).append((rel, i + 1, m.group(1)))

    def loc(self, name):
        hits = self.where.get(name, [])
        if len(hits) != 1:
            raise SystemExit('declaration %r: %d matches in the source' % (name, len(hits)))
        return hits[0]

    def text(self, name):
        """Statement of a theorem (up to ':='), or the whole of a definition."""
        rel, ln, kind = self.loc(name)
        lines = self.files[rel]
        out = []
        k = ln - 1
        if kind == 'def':
            while k < len(lines) and lines[k].strip() != '':
                out.append(lines[k])
                k += 1
            return '\n'.join(out)
        while k < len(lines):
            line = lines[k]
            m = re.search(r'\s*:=(\s*by)?\s*$', line)
            if m:
                out.append(line[:m.start()])
                break
            out.append(line)
            k += 1
            if k - ln > 80:
                raise SystemExit('statement of %r does not end within 80 lines' % name)
        return '\n'.join(out).rstrip()


def same_statement(src, name, derived):
    """True if `derived` has, word for word, the statement of `name` after its first hypothesis."""
    def body(n):
        m = re.match(r'theorem\s+%s\s+\(hHB : \w+\)\s*:(.*)\Z' % re.escape(n), src.text(n), re.S)
        if not m:
            raise SystemExit('head of %r not as expected' % n)
        return m.group(1).split()
    return body(name) == body(derived)


def counted_set(src, name):
    """The words of the set `{p : ... | ...}` in the statement of `name`."""
    text = src.text(name)
    start = text.index('{p : ')
    end = text.index('}', start) + 1
    if '{' in text[start + 1:end]:
        raise SystemExit('set of %r not as expected' % name)
    return text[start:end].split()


def product_factor(src, name):
    """The words of the factor `(1 - ...) ^ ... * (1 - ...)` of the product in `name`."""
    text = src.text(name)
    m = re.search(r'\(1 - \(1 : ℝ\) / .*\(1 - \(nu_p p (\w) : ℝ\) / \(\(p : ℕ\) : ℝ\)\)', text, re.S)
    if not m:
        raise SystemExit('factor of the product in %r not found' % name)
    return re.sub(r'\b%s\b' % m.group(1), 'J', m.group(0)).split()


def esc(text):
    """Escape the two characters that Markdown reads as emphasis, in hand-written formulas."""
    return text.replace('_', '\\_').replace('*', '\\*')


def depends_on(src, names):
    """Project definitions (public `def`s) on which the statements `names` depend, transitively."""
    defs = {n for n, hits in src.where.items() for rel, ln, kind in hits
            if kind == 'def' and len(hits) == 1
            and not src.files[rel][ln - 1].startswith('private')}

    def refs(text, skip=None):
        toks = set(re.findall(r"(?<![.A-Za-z0-9_])[A-Za-z_][A-Za-z0-9_']*", text))
        return {t for t in toks if t in defs and t != skip}
    seen, todo = set(), [t for n in names for t in refs(src.text(n))]
    while todo:
        t = todo.pop()
        if t not in seen:
            seen.add(t)
            todo += list(refs(src.text(t), skip=t))
    return seen


class Doc:
    """Collects the paragraphs. Links are reference-style, so that the text stays readable as text."""

    def __init__(self, src, commit):
        self.src, self.commit, self.out, self.refs = src, commit, [], []

    def url(self, name):
        rel, ln, _ = self.src.loc(name)
        return '%s/blob/%s/%s#L%d' % (GITHUB, self.commit, rel, ln)

    def ref(self, name):
        if name not in self.refs:
            self.refs.append(name)
        return name

    def link(self, name):
        return '[`%s`][%s]' % (name, self.ref(name))

    def where(self, name):
        rel, ln, _ = self.src.loc(name)
        return '[`%s:%d`][%s]' % (rel.split('/')[1], ln, self.ref(name))

    def place(self, name):
        rel, ln, _ = self.src.loc(name)
        return '`%s`, line %d' % (rel.split('/')[1], ln)

    def p(self, *chunks):
        self.out.append('\n'.join(chunks))

    def lean(self, name):
        self.out.append('```lean\n%s\n```' % self.src.text(name))

    def render(self):
        labels = [n.lower() for n in self.refs]
        if len(set(labels)) != len(labels):
            raise SystemExit('two link labels differ only in case')
        links = '\n'.join('[%s]: %s' % (n, self.url(n)) for n in self.refs)
        return '\n\n'.join(self.out + [links]) + '\n'


# ---------------------------------------------------------------------------------------------
# The paper's side (written by hand)
# ---------------------------------------------------------------------------------------------

# label -> number, as printed in the paper; compared with the .aux file under --aux
NUMBERS = {
    'thm:main': '1.1', 'cor:moments': '1.2', 'cor:R4': '1.3', 'thm:fractions': '1.4',
    'lem:dec': '2.1', 'lem:F': '2.2', 'lem:peel': '2.3', 'lem:euler': '2.4', 'lem:rho': '2.5',
    'lem:lattice': '3.1', 'cor:box': '3.2', 'lem:three': '4.1', 'lem:U3flat': '4.2',
    'prop:U3': '6.1', 'prop:D': '7.1', 'lem:coinc': '8.1', 'lem:22': '8.2', 'prop:old': '8.3',
    'lem:Y': '9.1', 'lem:identity': '9.2', 'lem:cumulant': '9.3', 'rem:factorial': '9.4',
    'lem:trunc': '9.5', 'prop:P3': '10.1', 'prop:sharph': '10.2', 'rem:prime': '10.3',
    'eq:Vk': '1.1', 'eq:mV': '1.2', 'eq:Sgq': '1.4', 'eq:Cj': '1.5', 'eq:MS2': '1.6',
    'eq:TD': '1.7', 'eq:HB': '5.1',
    'sec:four': '5', 'sec:U3': '6', 'sec:distinct': '7', 'sec:proof': '8', 'sec:R4': '9',
    'sec:remarks': '10',
}

MAIN = [
    dict(kind='Theorem', label='thm:main', lean='thm_main', paper="""\
> For all integers q > 1 and h ≥ 2,
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³ + 7P²·C₂(h;q) + 6P·C₃(h;q) + C₄(h;q),
>
> and, for every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;|C₂(h;q)| ≪ h(1 + log h)², &nbsp; |C₃(h;q)| ≪ h(1 + log h)⁴⁸, &nbsp; |C₄(h;q)| ≪_ε h^(1+ε).
>
> Consequently |V₄(q;h) − 3V₂(q;h)²| ≪_ε hP³ + h^(1+ε).""", notes=[
        'Five clauses joined by `∧`, in the order of the paper: the identity, the three bounds, the final bound.',
        '`V_moment 4 q h` is V₄(q;h), `P q` is P, and `C2 h q` is C₂(h;q): the arguments are in the order of the paper\'s notation.',
        'In each bound the constant `C` is quantified before `q` and `h`. In the bounds for C₂ and C₃ it is absolute; in the last two it depends on ε only.',
        '`hHB : HeathBrownBound` is the bound (5.1) of the paper, as a hypothesis (Section 5).',
    ]),
    dict(kind='Corollary', label='cor:moments', lean='cor_moments', paper="""\
> For all integers q > 1 and h ≥ 2, and every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;m₄(q;h) = 3m₂(q;h)²/q + O_ε( φ(q)·h + q·(φ(q)/q)⁴·h^(1+ε) ).""", notes=[
        'The O-term is written as a bound for the absolute value of the difference, with `C` depending on ε only.',
    ]),
    dict(kind='Corollary', label='cor:R4', lean='cor_R4', paper="""\
> For every ε > 0 and every integer h ≥ 2,
>
> &nbsp;&nbsp;&nbsp;&nbsp;R₄(h) = 3R₂(h)² + O_ε(h^(1+ε)).
>
> Consequently R₄(h) = 3(−h log h + Ah)² + O_ε(h^(3/2+ε)), &nbsp; where A = 2 − C₀ − log 2π and C₀ is Euler's constant.""", notes=[
        'Two clauses. The first is the first formula.',
        'The second clause is an implication: *if* `MS04R2Asymptotic` (the formula for R₂(h) in (1.6), Section 5), *then* the second formula. The first clause does not use it.',
        '`Real.eulerMascheroniConstant` is Euler\'s constant C₀.',
    ]),
    dict(kind='Theorem', label='thm:fractions', lean='thm_fractions', paper="""\
> Let nᵢ ≥ 1 and Qᵢ ≥ 1 be real numbers, 1 ≤ i ≤ 4, and B = maxᵢ Qᵢ·∏_{j≠i} nⱼ. For every ε > 0 the number of (a, q) ∈ ℤ⁴ × ℕ⁴ with
>
> &nbsp;&nbsp;&nbsp;&nbsp;0 < |aᵢ| ≤ nᵢ, &nbsp; qᵢ ≤ Qᵢ, &nbsp; Σᵢ aᵢ/qᵢ = 0, &nbsp; aᵢ/qᵢ + aⱼ/qⱼ ≠ 0 (i ≠ j)
>
> is ≪_ε B^(1+ε). In particular, for nᵢ = n and Qᵢ = Q it is ≪_ε (n³Q)^(1+ε).""", notes=[
        '`p` is the pair (a, q): `p.1 i` is aᵢ, an integer, and `p.2 i` is qᵢ, a natural number with `1 ≤ p.2 i` (ℕ in the paper is the set of positive integers).',
        'The fractions are added in ℚ.',
        '`Finset.univ.sup\'` over the four indices is the maximum defining B.',
        'The number of solutions is `Set.ncard` of the set of solutions; the set is finite (Section 6).',
        'The sentence "In particular …" is the case nᵢ = n, Qᵢ = Q, in which B = Qn³; it is not a separate declaration.',
    ]),
    dict(kind='Proposition', label='prop:P3', lean='prop_P3', paper="""\
> For every integer h ≥ 1 and every squarefree q > 1,
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³ + O_h(P²).""", notes=[
        'The order of the quantifiers is `∀ h, ∃ C, ∀ q`: the constant depends on h only.',
        'The second sentence of the proposition ("In particular, for fixed h, no bound of the form O(P^c) with c < 3 holds uniformly in q") is not a separate declaration.',
    ]),
    dict(kind='Proposition', label='prop:sharph', lean='prop_sharph', paper="""\
> Let h ≥ 1 be an integer and y ≥ 2 a real number, let q > 1 be a squarefree integer all of whose prime factors exceed max(h, y), and π = 1/P. Then
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³(1 − π)(1 − 6π(1 − π)) + 556·θ·P⁴h⁴/y &nbsp; (|θ| ≤ 1).
>
> For all such h and y there is such a q with 2 ≤ P < 2 + 4/y; if moreover y ≥ 10⁶h⁴, then V₄(q;h) − 3V₂(q;h)² ≤ −h.""", notes=[
        'Two clauses. In the first, "= … + 556·θ·P⁴h⁴/y with |θ| ≤ 1" is written as a bound for the absolute value of the difference.',
        'The second clause gives, for all h ≥ 1 and y ≥ 2, one q with all the stated properties, the last of them under the condition 10⁶h⁴ ≤ y.',
        'The last sentence of the proposition ("In particular no bound of the form |V₄ − 3V₂²| ≤ C·h^ϑ·P^c with ϑ < 1 holds for all q and h") is not a separate declaration.',
    ]),
    dict(kind='Remark', label='rem:prime', lean='rem_prime', paper="""\
> Let q = p be prime. The moments have period p in h; for 0 ≤ h < p and u = (h/p)(1 − h/p),
>
> &nbsp;&nbsp;&nbsp;&nbsp;m₂/p = u, &nbsp; m₄/p = u(1 − 3u), &nbsp; V₄ − 3V₂² = (1 − 1/p)⁻⁴·u(1 − 6u),
>
> which is at most 2 in absolute value.""", notes=[
        'Four clauses for 0 ≤ h < p (h is a natural number, so only `h < p` is written). `m_moment 2 p h / p` is m₂/p.',
        'The period and the bound for every h are three further declarations, shown below.',
        'The last sentence of the remark compares these values with the bounds of the paper; it is commentary and is not formalized.',
    ], extra=[('The period of mₖ', 'rem_prime_m_periodic'), ('The period of Vₖ, k ≥ 1', 'rem_prime_V_periodic'),
              ('The bound for every h', 'rem_prime_bound_all')]),
]

DEFS = [
    ('Moments', [
        ('P', 'P = P(q) = q/φ(q).', None),
        ('reducedResiduesCount', 'The inner sum in mₖ: the number of m with 1 ≤ m ≤ h and (m + n, q) = 1.', None),
        ('m_moment', 'mₖ(q;h) = Σ_{n=1}^{q} ( Σ_{1≤m≤h, (m+n,q)=1} 1 − (φ(q)/q)·h )^k.', None),
    ]),
    ('Exponential sums and Vₖ', [
        ('eExp', 'e(α) = e^(2πiα).', None),
        ('E_sum', 'E(α) = Σ_{m=1}^{h} e(mα).', None),
        ('V_moment_C', '(1.1): Vₖ(q;h) = Σ_{q₁,…,qₖ | q, qᵢ > 1} ∏ᵢ μ(qᵢ)/φ(qᵢ) · Σ_{1 ≤ aᵢ ≤ qᵢ, (aᵢ,qᵢ)=1, Σᵢ aᵢ/qᵢ ∈ ℤ} ∏ᵢ E(aᵢ/qᵢ).',
         '`Fintype.piFinset (fun _ : Fin k => S)` is the set of k-tuples with entries in `S`. The condition Σᵢ aᵢ/qᵢ ∈ ℤ is written "the rational number Σᵢ aᵢ/qᵢ has denominator 1".'),
        ('V_moment', 'Vₖ(q;h) as a real number.', {
            False: 'The sum (1.1) is a complex sum whose value is real, and `V_moment` is its real part. For squarefree q and h ≥ 1 the third clause of {lem_Y} (Lemma 9.1) equates `V_moment_C k q h` with a real number. For general q the sum does not change when q is replaced by its largest squarefree divisor, as in the paragraph after Theorem 1.1 of the paper; in Lean this is the private lemma {main_V_moment_C_radical}.',
            True: 'The sum (1.1) is a complex sum whose value is real, and `V_moment` is its real part. That the two are equal for all q > 1, k and h ≥ 1 is the theorem {V_moment_C_eq_ofReal} (Section 6).'}),
    ]),
    ('Singular series', [
        ('nu_p', 'ν_p(D): the number of residue classes modulo p occupied by D.', None),
        ('Sg_q', '(1.4): 𝔖(D;q) = ∏_{p|q} (1 − 1/p)^(−|D|) · (1 − ν_p(D)/p).', 'The exponent −|D| is an integer power.'),
        ('Sg0_q', '(1.4): 𝔖₀(D;q) = Σ_{J ⊆ D} (−1)^|D∖J| · 𝔖(J;q).', '|D∖J| is written `D.card - J.card`; J ranges over the subsets of D.'),
        ('Sg_full', '𝔖(D): the same product over all primes.', '`∏\'` is the infinite product over the primes (Section 6).'),
        ('Sg0_full', '𝔖₀(D) = Σ_{J ⊆ D} (−1)^|D∖J| · 𝔖(J).', None),
    ]),
    ('The sums Rₖ and Cⱼ', [
        ('distinctTuples', 'The k-tuples (d₁,…,dₖ) of distinct integers in [1, h].', 'A tuple of distinct integers is an injective map from `Fin k`.'),
        ('R_q', 'Rₖ(h;q) = Σ over the k-tuples of distinct integers in [1, h] of 𝔖₀({d₁,…,dₖ};q).', '`Finset.univ.image d` is the set {d₁,…,dₖ}.'),
        ('R_full', 'Rₖ(h): the same sum with 𝔖₀({d₁,…,dₖ}).', None),
        ('C2', '(1.5): C₂(h;q) = R₂(h;q) − h.', None),
        ('C3', '(1.5): C₃(h;q) = R₃(h;q) − 6R₂(h;q) + 2h.', None),
        ('C4', '(1.5): C₄(h;q) = R₄(h;q) − 3R₂(h;q)² − 12R₃(h;q) + 36R₂(h;q) − 6h.', None),
    ]),
    ("Cayley's cubic surface and the two hypotheses", [
        ('cayleySurface', 'The surface x₂x₃x₄ + x₁x₃x₄ + x₁x₂x₄ + x₁x₂x₃ = 0.', 'The indices 0, 1, 2, 3 stand for the paper\'s 1, 2, 3, 4.'),
        ('cayleyU', 'U: the complement in the surface of its nine lines, xᵢ = xⱼ = 0 (six lines) and xᵢ + xⱼ = xₖ + xₗ = 0 (three lines).',
         'The definition excludes every point with xᵢ + xⱼ = 0 for some i ≠ j, not only the points of the three lines. On the surface this is the same set: {cayleyU_iff_paperU}, where {paperU} is the paper\'s wording, word for word.'),
        ('cayleyCountAll', 'N*(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B}.', 'For integers, max |xᵢ| ≤ B is |xᵢ| ≤ ⌊B⌋.'),
        ('HeathBrownBound', '(5.1): N*(B) ≪ B(log 2B)⁷ for B ≥ 1.', None),
        ('MS04R2Asymptotic', '(1.6), second formula: R₂(h) = −h log h + Ah + O(h^(1/2+ε)), A = 2 − C₀ − log 2π.', None),
    ]),
]

INTERMEDIATE = [
    ('Lemma', 'lem:dec', 'lem_dec', '"x is determined by (α, y)" is written `x i = α i + y i`.'),
    ('Lemma', 'lem:F', 'lem_F', 'Four clauses, (i) to (iv).'),
    ('Lemma', 'lem:peel', 'lem_peel', ''),
    ('Lemma', 'lem:euler', 'lem_euler', 'Five clauses, (i) to (v).'),
    ('Lemma', 'lem:rho', 'lem_rho', ''),
    ('Lemma', 'lem:lattice', 'lem_lattice', 'The number of lattice points is `Set.ncard`.'),
    ('Corollary', 'cor:box', 'cor_box', 'The tree is a `SimpleGraph (Fin k)` with `IsTree`.'),
    ('Lemma', 'lem:three', 'lem_three', 'The intervals are closed, `[aL i, aR i]`; this contains the case of any interval with the same end points. log₂ is written `Real.log _ / Real.log 2`.'),
    ('Lemma', 'lem:U3flat', 'lem_U3flat', ''),
    ('Proposition', 'prop:U3', 'prop_U3', ''),
    ('Proposition', 'prop:D', 'prop_D', 'Hypothesis `HeathBrownBound`.'),
    ('Lemma', 'lem:coinc', 'lem_coinc', 'Two clauses: the explicit bound, then the bound with ≪.'),
    ('Lemma', 'lem:22', 'lem_22', 'Stated with the complex sum `V_moment_C` and the complex absolute value.'),
    ('Proposition', 'prop:old', 'prop_old', 'Hypothesis `HeathBrownBound`. For every q > 1, squarefree or not.'),
    ('Lemma', 'lem:Y', 'lem_Y', 'Five clauses: the two equalities of the display, the two of "Consequently", and (1.2).'),
    ('Lemma', 'lem:identity', 'lem_identity', 'Three clauses.'),
    ('Lemma', 'lem:cumulant', 'lem_cumulant', 'Four clauses.'),
    ('Lemma', 'lem:trunc', 'lem_trunc', 'Three clauses, for k ∈ {2, 3, 4}; one constant for all of them.'),
]

OTHER_DEFS = [
    ('ω(n)', 'omega'), ('E on ℝ/ℤ', 'E_circle'),
    ('ν_p(D_J), 𝔖(D_J;q), 𝔖₀(D;q) for tuples (Section 9)', 'nu_p_tuple Sg_tuple_q Sg0_tuple_q'),
    ('q₀ = ∏_{p ≤ X} p', 'primorial'), ('q̃ (Lemma 9.5)', 'truncMod'),
    ('‖x‖ for real x, and on ℝ/ℤ', 'distToInt normCircle'), ('F(x) = min(h, 1/‖x‖), F(0) = h', 'F_weight'),
    ('the inclusion of 𝔾 = (1/q)ℤ/ℤ in ℝ/ℤ', 'zmodToCircle'), ('den(x), ν(x), ℱ(d), x_p', 'den nu Fset primeComp'),
    ('admissible vector', 'Admissible'), ('Sol(𝐪), S(𝐪), λ(𝐪), L(𝐪)', 'Sol S_weight lambda_vec L_vec'),
    ('the graph Γ(𝐪)', 'gammaGraph'), ('ρ(t) (Lemma 2.5)', 'rho'), ('U₃♭(Y) (Section 4)', 'U3_flat'),
    ('U₃(q) (Section 6)', 'U3'), ('T_D(q), (1.7)', 'D_set T_D'),
    ('type 22; types 4, 31, 211', 'isType22 isType4_31_211'),
    ('the sum of Lemma 8.1; Σ₂₂ (Lemma 8.2)', 'coincSum Sigma22'),
    ('Y_d(n) and the expectation over ℤ/qℤ (Section 9)', 'Y_rv E_unif'),
]

# Comments of version 0.1.0 with section or equation numbers of an earlier numbering of the paper:
# (file, line in 0.1.0, text of the comment, the same text with the paper's numbers, says, paper).
# A comment is reported if its old text is still there, and passed over if the corrected text is.
COMMENT_ERRATA = [
    ('DistinctFour.lean', 7, '(Section 6 /', '(Section 7 /', 'Section 6', 'Section 7'),
    ('HeathBrown.lean', 525, '`prop_D` (Section 6)', '`prop_D` (Section 7)', 'Section 6', 'Section 7'),
    ('Coincident.lean', 9, '(Section 7 /', '(Section 8 /', 'Section 7', 'Section 8'),
    ('SingularSeriesR4.lean', 6, '(Section 8 /', '(Section 9 /', 'Section 8', 'Section 9'),
    ('SingularSeriesR4.lean', 8, 'from Section 8:', 'from Section 9:', 'Section 8', 'Section 9'),
    ('Main.lean', 14, '(Section 1 / Section 8)', '(Section 1 / Section 9)', 'Section 8', 'Section 9'),
    ('Defs.lean', 118, '(Section 8)', '(Section 9)', 'Section 8', 'Section 9'),
    ('Defs.lean', 122, '(Section 8)', '(Section 9)', 'Section 8', 'Section 9'),
    ('Defs.lean', 127, '(Section 8)', '(Section 9)', 'Section 8', 'Section 9'),
    ('Defs.lean', 342, '## Section 8:', '## Section 9:', 'Section 8', 'Section 9'),
    ('Remarks.lean', 7, '(Section 9 /', '(Section 10 /', 'Section 9', 'Section 10'),
    ('Remarks.lean', 9, 'from Section 9:', 'from Section 10:', 'Section 9', 'Section 10'),
    ('Remarks.lean', 280, 'Helpers for Section 9:', 'Helpers for Section 10:', 'Section 9', 'Section 10'),
    ('Defs.lean', 312, 'Section 1 (1.9) and Section 6.', 'Section 1 (1.7) and Section 7.',
     '(1.9) and Section 6', '(1.7) and Section 7'),
]


def comment_errata(src):
    """The rows of COMMENT_ERRATA still present in the source, with their present line numbers."""
    rows = []
    for f, ln, old, new, says, paper in COMMENT_ERRATA:
        lines = src.files['FourthMomentZ/' + f]
        # on its line of 0.1.0 if the file has not moved, otherwise within a few lines of it
        near = [ln - 1] if old in lines[ln - 1] or new in lines[ln - 1] else \
            range(max(0, ln - 16), min(len(lines), ln + 15))
        hits = [i for i in near if old in lines[i]]
        if len(hits) == 1:
            rows.append((f, hits[0] + 1, says, paper))
        elif hits or sum(new in lines[i] for i in near) != 1:
            raise SystemExit('comment %s:%d: neither the old nor the corrected text found once' % (f, ln))
    return rows


# ---------------------------------------------------------------------------------------------
# The document
# ---------------------------------------------------------------------------------------------

def build(src, commit, doi=None):
    d = Doc(src, commit)
    primitive = ['thm_main_of_primitive', 'cor_moments_of_primitive', 'cor_R4_of_primitive']
    has_primitive = [n in src.where for n in primitive]
    if any(has_primitive) != all(has_primitive):
        raise SystemExit('only some of %s are in the source' % primitive)
    has_primitive = all(has_primitive)
    for name in ['thm_fractions', 'prop_D'] + (['thm_main', 'cor_moments', 'cor_R4'] if has_primitive else []):
        if not same_statement(src, name, name + '_of_primitive'):
            raise SystemExit('%s_of_primitive does not have the statement of %s' % (name, name))
    alignment = ['Sg_full_multipliable', 'Sg_q_primorial_tendsto_Sg_full', 'V_moment_C_eq_ofReal',
                 'thm_fractions_set_finite']
    has_alignment = [n in src.where for n in alignment]
    if any(has_alignment) != all(has_alignment):
        raise SystemExit('only some of %s are in the source' % alignment)
    has_alignment = all(has_alignment)
    if has_alignment:
        if counted_set(src, 'thm_fractions_set_finite') != counted_set(src, 'thm_fractions'):
            raise SystemExit('thm_fractions_set_finite is not about the set of thm_fractions')
        if product_factor(src, 'Sg_full_multipliable') != product_factor(src, 'Sg_full'):
            raise SystemExit('Sg_full_multipliable is not about the product of Sg_full')
        if not src.text('thm_fractions_set_finite').rstrip().endswith('}.Finite'):
            raise SystemExit('thm_fractions_set_finite does not end with .Finite')
    errata = comment_errata(src)
    if src.digest == V010_DIGEST:
        if doi is not None:
            raise SystemExit('these are the Lean files of version 0.1.0; --doi is for later versions')
        archive = ('The Lean files of this commit are those archived at [doi:%s](https://doi.org/%s) '
                   '(version 0.1.0).' % (LEAN_DOI, LEAN_DOI))
    elif doi is None:
        archive = ('The Lean files of this commit are later than version 0.1.0, which is archived at '
                   '[doi:%s](https://doi.org/%s); the version number in `lakefile.toml` is %s.'
                   % (LEAN_DOI, LEAN_DOI, src.version))
    else:
        archive = ('This is version %s of the formalization. This version is archived at '
                   '[doi:%s](https://doi.org/%s).' % (src.version, doi, doi))
    num = NUMBERS

    def fill(text):
        return re.sub(r'\{([A-Za-z0-9_]+)\}', lambda m: d.link(m.group(1)), text)

    main_names = [m['lean'] for m in MAIN] + [e for m in MAIN for _, e in m.get('extra', [])]
    main_lines = sum(src.text(n).count('\n') + 1 for n in main_names)
    def_names = [n for _, items in DEFS for n, _, _ in items]
    def_lines = sum(src.text(n).count('\n') + 1 for n in def_names)
    all_defs = sum(1 for n, hits in src.where.items()
                   for rel, ln, kind in hits if kind == 'def' and rel.endswith('/Defs.lean'))
    other_names = [n for _, names in OTHER_DEFS for n in names.split()]
    listed = set(def_names) | set(other_names)
    missing = [n for n, hits in src.where.items() for rel, ln, kind in hits
               if kind == 'def' and rel.endswith('/Defs.lean') and n not in listed]
    if missing:
        raise SystemExit('definitions of Defs.lean not listed in the map: %s' % missing)
    need = depends_on(src, main_names)
    if need != set(def_names):
        raise SystemExit('Section 4 does not list exactly the definitions used by Section 3: %s'
                         % sorted(need ^ set(def_names)))

    d.p('# Correspondence between the paper and its Lean formalization')
    d.p('**Paper.** *The fourth moment of reduced residues in short intervals*, '
        '[doi:%s](https://doi.org/%s). The numbers of results and equations below are those of this '
        'version; the version submitted for publication has the same numbering.' % (PAPER_DOI, PAPER_DOI))
    d.p('**Formalization.** %s at commit `%s`. %s Lean toolchain `%s`, '
        'Mathlib at the tag `%s`. All declarations are in the namespace `FourthMomentZ`. '
        'Every link below points to a line of this commit.'
        % (GITHUB, commit, archive, src.toolchain, src.mathlib))

    # ---- 1
    d.p('## 1. What the formalization establishes, and what it does not')
    d.p('Each theorem listed in this document is proved in Lean 4 with Mathlib from the '
        'hypotheses written in its statement. The proofs are checked by Lean when the project is built.')
    d.p('The main results are proved under one hypothesis, `HeathBrownBound`. It is the bound (5.1) of the '
        'paper, which the paper derives from a theorem of Heath-Brown. The second formula of Corollary 1.3 '
        'uses in addition `MS04R2Asymptotic`, the formula for R₂(h) in (1.6), due to Montgomery and '
        'Soundararajan. Both are hypotheses written in the statements, not axioms (Section 5). '
        'Propositions 10.1 and 10.2 and Remark 10.3 use neither.'
        + (' Theorems 1.1 and 1.4 and Corollaries 1.2 and 1.3 are also proved under '
           '`HeathBrownPrimitiveBound`, the bound of Heath-Brown in the form in which the paper quotes '
           'it (Section 5).' if has_primitive else ''))
    d.p('The formalization does not establish:',
        '',
        '- that the Lean statements say what the paper says. This is a matter of reading; Sections 3 to 5 '
        'put the two texts side by side to make that reading short;',
        '- the two cited theorems;',
        '- the proofs as they are written in the paper. The formal proof follows the same route '
        '(Section 7 lists the intermediate statements), but what Lean checks is the formal proof;',
        '- the parts of the paper listed in Section 8;',
        '- anything about the novelty of the results.')

    # ---- 2
    d.p('## 2. How to read this document')
    d.p('To be convinced that the main results hold as they are stated in the paper, it suffices to compare:',
        '',
        '- the %d statements of Section 3 (%d lines of Lean);' % (len(main_names), main_lines),
        '- the %d definitions of Section 4 (%d lines of Lean), which are all the definitions of the '
        'project on which those statements depend;' % (len(def_names), def_lines),
        '- the two hypotheses of Section 5.')
    d.p('The other %d numbered results and %d definitions (Section 7) are intermediate. Their agreement '
        'with the paper is not needed for the correctness of the main results, because the proofs are '
        'checked by Lean; they are listed to show that the formalization follows the paper.'
        % (len(INTERMEDIATE), all_defs - sum(1 for n in def_names if src.loc(n)[0].endswith('/Defs.lean'))))
    d.p('Reading the Lean text:',
        '',
        '- "X ≪ Y" is written `∃ C : ℝ, 0 < C ∧ ∀ …, X ≤ C * Y`, with `C` quantified before `q` and `h`; '
        '"X ≪\\_ε Y" is written `∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ …, X ≤ C * Y`.',
        '- `(h : ℝ)` is the natural number `h` regarded as a real number.',
        '- `Nat.totient` is φ, `moebius` is μ, `Real.log` is the natural logarithm, `q.primeFactors` is the '
        'set of primes dividing `q`, and `q.divisors.erase 1` is the set of divisors of `q` other than 1.',
        '- `Fin k` is the set {0, …, k − 1}; tuples are indexed from 0.')

    # ---- 3
    d.p('## 3. The main statements')
    for m in MAIN:
        d.p('### %s %s' % (m['kind'], num[m['label']]))
        d.p('**Paper.**', '', esc(m['paper']))
        d.p('**Lean.** %s (%s)' % (d.link(m['lean']), d.place(m['lean'])))
        d.lean(m['lean'])
        d.p('**Reading notes.**', '', *['- ' + fill(n) for n in m['notes']])
        for what, e in m.get('extra', []):
            d.p('%s: %s (%s)' % (what, d.link(e), d.place(e)))
            d.lean(e)

    # ---- 4
    d.p('## 4. The definitions used by the main statements')
    d.p('These are the %d definitions of the project that occur in the statements of Section 3, directly or '
        'through one another. For each: the paper\'s definition, the Lean text, and a note where the Lean '
        'text is not a word-for-word transcription.' % len(def_names))
    for title, items in DEFS:
        d.p('### %s' % title)
        for name, paper, note in items:
            d.p('**%s** — %s' % (esc(paper), d.where(name)))
            d.lean(name)
            if isinstance(note, dict):
                note = note[has_alignment]
            if note:
                d.p('*Note.* ' + fill(note))

    # ---- 5
    d.p('## 5. The two cited theorems')
    d.p('### 5.1 Heath-Brown: rational points on Cayley\'s cubic surface')
    d.p('**Published statement.** D. R. Heath-Brown, *The density of rational points on Cayley\'s cubic '
        'surface*, Proceedings of the Session in Analytic Number Theory and Diophantine Equations, Bonner '
        'Math. Schriften 360, Univ. Bonn, 2003; quoted here from arXiv:math/0210333, Introduction. '
        'With U the complement of the nine lines in the surface,')
    d.p('> N\\*(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B}, &nbsp; N(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B, x primitive},',
        '>',
        '> where x is primitive if h.c.f.(x₁, x₂, x₃, x₄) = 1; N\\*(B) = Σ\\_{h ≤ B} N(B/h); and',
        '>',
        '> **Theorem.** B(log B)⁶ ≪ N(B) ≪ B(log B)⁶.')
    d.p('**In the paper (Section 5).** The same U, N and N\\*. The upper bound is used in the form '
        'N(B) ≪ B(log 2B)⁶ for B ≥ 1, and with N\\*(B) = Σ\\_{d ≤ B} N(B/d) it gives (5.1), '
        'N\\*(B) ≪ B(log 2B)⁷ for B ≥ 1.')
    d.p('**In Lean.**')
    rows = [
        ('cayleyU', 'U, as used in the statements'),
        ('paperU', 'U, in the wording of the paper and of Heath-Brown'),
        ('cayleyU_iff_paperU', 'the two are the same set'),
        ('cayleyPrimitive', 'primitive: the greatest common divisor of the four coordinates is 1'),
        ('cayleyCountPrim', 'N(B)'),
        ('cayleyCountPrim_eq_paper', 'N(B) is the same with `paperU` in place of `cayleyU`'),
        ('cayleyCountAll', 'N*(B)'),
        ('cayleyCountAll_eq_sum_prim', 'N*(B) = Σ_{1 ≤ d ≤ B} N(B/d), proved'),
        ('HeathBrownPrimitiveBound', 'the hypothesis N(B) ≤ C·B·(log 2B)⁶ for B ≥ 1'),
        ('HeathBrownBound_of_primitive', 'it implies `HeathBrownBound`, that is (5.1), proved'),
        ('thm_fractions_of_primitive', 'Theorem 1.4 under `HeathBrownPrimitiveBound`'),
        ('prop_D_of_primitive', 'Proposition 7.1 under `HeathBrownPrimitiveBound`'),
    ]
    if has_primitive:
        rows += [
            ('thm_main_of_primitive', 'Theorem 1.1 under `HeathBrownPrimitiveBound`'),
            ('cor_moments_of_primitive', 'Corollary 1.2 under `HeathBrownPrimitiveBound`'),
            ('cor_R4_of_primitive', 'Corollary 1.3 under `HeathBrownPrimitiveBound`; the second formula '
                                    'also under `MS04R2Asymptotic`'),
        ]
    d.p('| Declaration | Location | Content |', '|---|---|---|',
        *['| `%s` | %s | %s |' % (n, d.where(n), c.replace('*', '\\*').replace('Σ_', 'Σ\\_')) for n, c in rows])
    d.lean('HeathBrownPrimitiveBound')
    d.p('Each theorem "under `HeathBrownPrimitiveBound`" in the table has, word for word, the statement '
        'of the theorem with `HeathBrownBound` (Sections 3 and 7), with that one hypothesis replaced.')
    step = ('From the published bound to `HeathBrownPrimitiveBound`. The counting function is the same. '
            'The published bound N(B) ≪ B(log B)⁶ is a statement for large B; the hypothesis is stated for '
            'every B ≥ 1 with log 2B. On a bounded range of B the count N(B) is bounded and '
            'B(log 2B)⁶ ≥ (log 2)⁶ > 0, so the two forms differ only in the constant. This is the remark '
            '"for bounded B this is trivial, after enlarging the constant" of Section 5 of the paper.')
    if has_primitive:
        d.p('**Left to the reader.** One step is not in Lean. ' + step)
    else:
        d.p('**Left to the reader.** Two steps are not in Lean.',
            '',
            '1. ' + step,
            '2. Theorem 1.1 and Corollaries 1.2 and 1.3 are stated with `HeathBrownBound`. Under '
            '`HeathBrownPrimitiveBound` they follow by composing with `HeathBrownBound_of_primitive`, for '
            'example `thm_main (HeathBrownBound_of_primitive h)`; this composition is not a separate '
            'declaration.')

    d.p('### 5.2 Montgomery and Soundararajan: the sum R₂(h)')
    d.p('**Published statement.** H. L. Montgomery and K. Soundararajan, *Primes in short intervals*, '
        'Comm. Math. Phys. 252 (2004), 589–617; quoted here from arXiv:math/0409258, with its numbering. '
        'There Rₖ(h) is defined by (8) as the sum of 𝔖₀(D) over the k-tuples of distinct integers in '
        '[1, h], and for an integer h > 1')
    d.p('> (16) &nbsp; R₂(h) = −h log h + Ah + O(h^(1/2+ε)), &nbsp; with A = 2 − C₀ − log 2π and C₀ Euler\'s constant.')
    d.p('**In the paper.** The second formula of (1.6). It is used only for the second formula of Corollary 1.3.')
    d.p('**In Lean.** %s (%s); it occurs only as the premise of the second clause of %s.'
        % (d.link('MS04R2Asymptotic'), d.place('MS04R2Asymptotic'), d.link('cor_R4')))
    d.lean('MS04R2Asymptotic')
    d.p('**Left to the reader.** That `R_full 2 h` is the R₂(h) of the cited paper. The definitions of '
        'Section 4 are those of the paper; the cited paper prints the sign in its definition (5) of 𝔖₀ as '
        '(−1)^|J|, where the paper has (−1)^|D∖J| (see the remark before (1.6) in the paper). For a set D '
        'of two elements the two signs agree, so R₂(h) is the same.')

    # ---- 6
    d.p('## 6. Lean conventions that could hide a difference')
    d.p('In Lean every expression has a value, including some that are undefined on paper. The cases that '
        'occur in Sections 3 and 4:')
    if has_alignment:
        row_product = (
            '| `∏\'` of a family whose product does not converge is 1 | %s | The product converges: '
            'theorem %s, for every J ⊆ [1, h] with at most 4 elements, which are the sets that occur in '
            '`R_full k h` for k ≤ 4. The limit of the products over the primes up to y is `Sg_full J`: '
            'theorem %s. |'
            % (d.link('Sg_full'), d.link('Sg_full_multipliable'), d.link('Sg_q_primorial_tendsto_Sg_full')))
        row_ncard = ('| `Set.ncard` of an infinite set is 0 | %s | The set is finite, for all real nᵢ and '
                     'Qᵢ: theorem %s. |' % (d.link('thm_fractions'), d.link('thm_fractions_set_finite')))
        row_real = ('| `V_moment` is a real part | every statement with Vₖ | The sum (1.1) is equal to '
                    'its real part for all q > 1, k and h ≥ 1: theorem %s. |' % d.link('V_moment_C_eq_ofReal'))
    else:
        row_product = (
            '| `∏\'` of a family whose product does not converge is 1 | %s | The product converges: private '
            'theorem %s, for every J ⊆ [1, h] with at most 4 elements, which are the sets that occur in '
            '`R_full k h` for k ≤ 4. The limit over the primes up to y is identified with `Sg_full J` in %s. |'
            % (d.link('Sg_full'), d.link('ssr4_multipliable_fac'), d.link('ssr4_tendsto_Sg_primorial')))
        row_ncard = ('| `Set.ncard` of an infinite set is 0 | %s | The set is finite: each aᵢ is at most nᵢ '
                     'in absolute value, and 1 ≤ qᵢ ≤ Qᵢ. |' % d.link('thm_fractions'))
        row_real = ('| `V_moment` is a real part | every statement with Vₖ | The sum is real (note to '
                    '`V_moment` in Section 4). |')
    d.p('| Convention | Where it occurs | Why it changes nothing here |', '|---|---|---|',
        row_product,
        row_ncard,
        '| `x / 0 = 0` | the quotients by φ(qᵢ), qᵢ, q, p, y and P | None of these is 0: qᵢ ≥ 2 in (1.1), '
        'φ(n) ≥ 1 for n ≥ 1, q > 1, p is prime, y ≥ 2, P ≥ 1; in Theorem 1.4 the condition `1 ≤ p.2 i` is '
        'part of the set. |',
        '| subtraction of natural numbers stops at 0 | `D.card - J.card` in %s and %s | J is a subset of D. |'
        % (d.link('Sg0_q'), d.link('Sg0_full')),
        '| `Real.log x` is defined for x ≤ 0, and `x ^ y` for real y and x ≤ 0 | `Real.log h`, '
        '`Real.log (2 * B)`, `(h : ℝ) ^ (1 + ε)`, `B ^ (1 + ε)` | h ≥ 2 and B ≥ 1 in every statement. |',
        row_real)
    if has_alignment:
        d.p('The theorems named in the table are stated as follows.')
        for n in alignment:
            d.p('%s (%s)' % (d.link(n), d.place(n)))
            d.lean(n)
    d.p('The same conventions occur in the intermediate statements of Section 7: `Set.ncard` in '
        'Lemma 3.1, Corollary 3.2 and Lemma 4.1 (bounded sets of lattice points, hence finite).')

    # ---- 7
    d.p('## 7. Intermediate results and the other definitions')
    d.p('In Sections 2 to 8 of the paper q > 1 is a fixed squarefree integer and h ≥ 2; in Section 9, '
        'h ≥ 1. The Lean statements carry these as hypotheses where they are used (`1 < q`, '
        '`Squarefree q`, `2 ≤ h` or `1 ≤ h`).')
    d.p('| Paper | Lean declaration | Location | Note |', '|---|---|---|---|',
        *['| %s %s | `%s` | %s | %s |' % (k, num[lab], n, d.where(n), note)
          for k, lab, n, note in INTERMEDIATE])
    d.p('The definitions of `Defs.lean` not shown in Section 4:')
    d.p('| Paper | Lean definition |', '|---|---|',
        *['| %s | %s |' % (esc(paper), ', '.join(d.link(n) for n in names.split()))
          for paper, names in OTHER_DEFS])
    d.p('The group 𝔾 = (1/q)ℤ/ℤ is represented by `ZMod q`, the class of a modulo q standing for a/q, '
        'and ℝ/ℤ by `AddCircle (1 : ℝ)`.')

    # ---- 8
    d.p('## 8. What is not formalized' + (', and slips in comments' if errata else ''))
    d.p('Not formalized:',
        '',
        '- Remark 9.4, which the paper states is not used in the proofs. There is no declaration for it. '
        'The number X of reduced residues in an interval and its factorial moments are private helpers '
        'in `Remarks.lean` (%s, %s), used in the proofs of that file.' % (d.link('rmX'), d.link('rmF')),
        '- Remark 10.4 (an open question) and Remark 10.5 (numerical observations, not used in the proofs).')
    d.p('Sentences of the paper that are consequences or commentary and have no declaration of their own: '
        'the closing sentences "In particular …" of Theorem 1.4 and of Propositions 10.1 and 10.2, and the '
        'last sentence of Remark 10.3 (see the reading notes in Section 3).')
    if errata:
        d.p('Some comments in the Lean files give section and equation numbers of the paper that are off. '
            'They are comments only; no statement is affected.')
        d.p('| File and line | Comment says | Paper |', '|---|---|---|',
            *['| `%s:%d` | %s | %s |' % e for e in errata])

    # ---- 9
    d.p('## 9. Checking again')
    d.p('- **Build.** `lake exe cache get && lake build` in a checkout of the commit above. The '
        'repository\'s GitHub Actions workflow runs the build on every push; its runs are public on the '
        'Actions page of the repository.',
        '- **No `sorry`.** A proof left open with `sorry` gives a warning, not a build failure. The text '
        'search `grep -rnE \'\\b(sorry|admit|native_decide)\\b|^(private |protected )?(axiom|unsafe|opaque) \' '
        'FourthMomentZ FourthMomentZ.lean` returns no line.',
        ('- **Axioms.** The workflow also runs `lake env lean AxiomCheck.lean`. That file fails unless '
         'each theorem listed in it depends on no axiom other than `propext`, `Classical.choice` and '
         '`Quot.sound`, and it prints the axioms of each in the log of the build.'
         if src.axiom_check else
         '- **Axioms.** The build of this commit does not print the axioms. To see those on which a '
         'theorem depends, compile a file containing `import FourthMomentZ` and '
         '`#print axioms FourthMomentZ.thm_main`. The README of the repository reports `propext`, '
         '`Classical.choice` and `Quot.sound` for the main theorems.'),
        '- **This document.** It is produced by `build_map.py` from the Lean source: every statement, '
        'line number and link is read from the source by the name of the declaration. '
        '`build_map.py REPO --check FILE` fails if the document and the source differ.')
    return d.render()


def check_aux(path):
    aux = {}
    for line in open(path, encoding='utf-8', errors='replace'):
        m = re.match(r'\\newlabel\{([^}@]*)\}\{\{([^}]*)\}', line)
        if m:
            aux[m.group(1)] = m.group(2)
    bad = [(k, v, aux.get(k)) for k, v in NUMBERS.items() if aux.get(k) != v]
    if bad:
        raise SystemExit('numbers differ from the .aux file: %s' % bad)


def head_commit(repo):
    """The hash of the commit checked out in REPO, read as text from the files of `.git`."""
    git = os.path.join(repo, '.git')
    try:
        head = open(os.path.join(git, 'HEAD'), encoding='utf-8').read().strip()
        if head.startswith('ref: '):
            ref = head[5:]
            path = os.path.join(git, *ref.split('/'))
            if os.path.exists(path):
                head = open(path, encoding='utf-8').read().strip()
            else:
                packed = open(os.path.join(git, 'packed-refs'), encoding='utf-8').read()
                head = re.search(r'^([0-9a-f]{40}) %s$' % re.escape(ref), packed, re.M).group(1)
    except (OSError, AttributeError):
        raise SystemExit('HEAD: the checked-out commit cannot be read from .git; give its full hash')
    return head


def main(argv):
    if len(argv) < 3:
        raise SystemExit(__doc__)
    repo = argv[1]
    doi = None
    if argv[2] == '--check':
        opts = argv[2:]
        if len(argv) < 4 or not os.path.exists(argv[3]):
            raise SystemExit('--check: no map file to check; generate it first with\n'
                             '    python3 -I -B %s REPO HEAD --out CORRESPONDENCE_MAP.md' % argv[0])
        have = open(argv[3], encoding='utf-8').read()
        found = re.search(r'at commit `([0-9a-f]{40})`', have)
        if not found:
            raise SystemExit('no commit hash in the map')
        commit = found.group(1)
        found = re.search(r'This version is archived at \[doi:([^\]]+)\]', have)
        if found:
            doi = found.group(1)
    else:
        commit, opts = argv[2], argv[3:]
        if commit == 'HEAD':
            commit = head_commit(repo)
        if '--doi' in opts:
            doi = opts[opts.index('--doi') + 1]
            if not re.fullmatch(r'10\.[0-9]+/[A-Za-z0-9._-]+', doi):
                raise SystemExit('DOI not of the form 10.NNNN/suffix')
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise SystemExit('COMMIT must be a full 40-character hash')
    if '--aux' in opts:
        check_aux(opts[opts.index('--aux') + 1])
    text = build(Source(repo), commit, doi)
    if '--check' in opts:
        have = open(opts[opts.index('--check') + 1], encoding='utf-8').read()
        if have != text:
            raise SystemExit('the map differs from what the source gives')
        print('the map agrees with the source')
    elif '--out' in opts:
        target = opts[opts.index('--out') + 1]
        with open(target, 'w', encoding='utf-8', newline='\n') as fh:
            fh.write(text)
        print('%s written for commit %s' % (target, commit))
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main(sys.argv)
