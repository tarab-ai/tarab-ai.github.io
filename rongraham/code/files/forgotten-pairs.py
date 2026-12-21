#!/usr/bin/env python3
"""forgotten-pairs.py: the counts behind writing/04-forgotten.md.

Stdlib only; reads nothing from disk. The data table below lists the 62 unique
(later <- earlier) paper pairs that portrait/B-counts.py (section 4) extracts from
the `uncited-precedent` lines of the paper notes in zk/papers, in the same order
(sorted by gap). Each pair carries the class an automated reader assigned after
opening the later paper's reference list in corpus/text/<id>.txt:

  A  the same result or construction appears again, and the earlier paper is not cited
  B  the same technique is reused, and the earlier paper is not cited
  C  related but different, so the link is weak (thematic, classical, or the reader's analogy)
  D  the earlier paper is in fact cited

Columns: later, earlier, later year, earlier year, later coauthors, earlier coauthors
(besides Graham, as keyed in B-counts.py; '-' = solo), share a hub (from B-counts.py),
later-paper kind, class, short reason.
Run:  python3 writing/code/forgotten-pairs.py
"""
import statistics
from collections import Counter

ROWS = [
    ('1964_05_fibonacci', '1964_02_erdos', 1964, 1964, '-', '-', True, 'research', 'B', "property (B) proved by the induction of Folkman's criterion (1964_02 Thm 1); same year"),
    ('1964_05_fibonacci', '1964_01_unit_fractions', 1964, 1964, '-', '-', True, 'research', 'C', 'subset-sum reflection p <-> sum-p is an elementary symmetry'),
    ('1972_07_fibonacci_sums', '1972_01_frobenius', 1972, 1972, 'erdos', 'erdos', True, 'research', 'C', "two-generator Frobenius number is Sylvester's; cited from Mendelsohn"),
    ('1985_04_radon', '1985_01_covering_radius', 1985, 1985, 'diaconis', 'sloane', True, 'research', 'C', "Lloyd-polynomial link is the reader's analogy"),
    ('1972_10_convex_hull', '1971_07_sorting', 1972, 1971, '-', '-', True, 'research', 'C', 'sorting bound cited from Ford-Johnson; nothing of 1971_07 needed'),
    ('1981_09_permanents', '1980_08_unimodality', 1981, 1980, 'chung+diaconis+mallows', 'chung+fishburn', True, 'research', 'C', 'log-concavity of different objects; "same phenomenon"'),
    ('1982_02_all_sparse_graphs', '1981_11_graph_decomposition', 1982, 1981, 'babai+chung+erdos+spencer', 'chung+erdos', True, 'research', 'C', 'note concerns 1981_11 not citing 1982_02 (received 1980); thematic'),
    ('1982_05_hypergraph_decomposition', '1981_11_graph_decomposition', 1982, 1981, 'chung+erdos', 'chung+erdos', True, 'research', 'C', 'cites the sibling Combinatorica 1981 paper; "unavoidable" is thematic'),
    ('1982_09_fkg_inequality', '1981_09_permanents', 1982, 1981, '-', 'chung+diaconis+mallows', True, 'survey', 'C', 'a log-concavity of another kind (permanents, not FKG)'),
    ('1985_06_isometric', '1984_02_isometric_embedding', 1985, 1984, 'winkler', '-', True, 'research', 'A', 'determinant theorem and dim_I = n_- reprinted with the same proof and slip'),
    ('1969_08_packing', '1967_01_triangle', 1969, 1967, 'folkman', '-', True, 'research', 'C', 'shares the triangular grid; 1967 box principle vs 1969 maximality'),
    ('1970_06_programming', '1968_01_modulo_1', 1970, 1968, 'burr', 'lint', True, 'research', 'C', "three-gap reading is the reader's hypothesis"),
    ('1982_09_fkg_inequality', '1980_08_unimodality', 1982, 1980, '-', 'chung+fishburn', True, 'survey', 'D', 'in the reference list (cited for the conjecture)'),
    ('1972_14_allocation', '1969_02_multiprocessing', 1972, 1969, 'garey+ullman', '-', True, 'research', 'C', 'generic reduction; the 1972 survey containing it is cited'),
    ('1973_01_increasing_paths', '1970_03_magnetic', 1973, 1970, 'kleitman', '-', False, 'research', 'C', 'exchange programs vs increasing paths; analogy'),
    ('1978_02_ramsey_theory', '1975_05_multicolor', 1978, 1975, 'rothschild', 'chung', True, 'survey', 'C', 'C4 bound listed in a survey with a pointer to Burr; stated, not derived'),
    ('1978_02_ramsey_theory', '1975_08_recent_ramsey', 1978, 1975, 'rothschild', 'rothschild', True, 'survey', 'C', 'expository overlap between two surveys'),
    ('1977_05_extremal_density', '1973_04_euclidean_ramsey_ii', 1977, 1973, 'spencer+witsenhausen', 'erdos+montgomery+rothschild+spencer+straus', True, 'research', 'C', 'mod-3 speculation in another setting'),
    ('1982_04_tiling', '1978_08_baxter', 1982, 1978, 'chung+gilbert+lint+shearer', 'chung+hoggatt+kleiman', True, 'research', 'C', 'tilings = Baxter numbers is a later identification'),
    ('1987_05_random_walks', '1983_05_shuffles', 1987, 1983, 'chung+diaconis', 'diaconis+kantor', True, 'research', 'C', 'ord_2(p) as a shuffle order; thematic'),
    ('2010_11_bus', '2006_07_noc', 2010, 2006, 'cheng-c+wang-r+young-e', 'chen-h+cheng-c+hu+zhu-y', True, 'research', 'C', "bus vs NoC trade-off; reader's inference"),
    ('2008_05_products', '2004_01_de_bruijn', 2008, 2004, 'diaconis', 'cooper', False, 'research', 'C', 'folklore cutting-down lemma vs Jacobi logarithm; different uses'),
    ('1969_04_irreducibility', '1964_04_polynomial', 1969, 1964, 'brown-w', '-', False, 'research', 'C', 'not an uncited-precedent link (analogous-to line; extraction artifact)'),
    ('2011_01_bus', '2006_07_noc', 2011, 2006, 'cheng-c+chou+wang-r+young-e+zhang', 'chen-h+cheng-c+hu+zhu-y', True, 'research', 'C', 'as 2010_11'),
    ('1970-TM_certain_sums', '1964_01_unit_fractions', 1970, 1964, 'pollak', '-', True, 'tech-memo', 'C', 'prime dividing one denominator: standard'),
    ('1970_02_nonlinear', '1964_02_erdos', 1970, 1964, 'pollak', '-', False, 'research', 'C', 'same object floor(t*a^n), different result'),
    ('1970_01_irregularities', '1963_01_uspensky', 1970, 1963, 'berlekamp', '-', False, 'research', 'C', 'Beatty gap pattern is elementary'),
    ('1970_02_nonlinear', '1963_01_uspensky', 1970, 1963, 'pollak', '-', False, 'research', 'C', "Beatty's theorem is classical; cited from Niven"),
    ('1971_02_tournament', '1964_03_quadruples', 1971, 1964, 'spencer', '-', True, 'research', 'C', "residue patterns; reader's hypothesis"),
    ('1972_07_fibonacci_sums', '1964_05_fibonacci', 1972, 1964, 'erdos', '-', True, 'research', 'A', 'deleting two Fibonacci terms kills completeness; credited to Lekkerkerker'),
    ('1981_02_monochromatic_lines', '1973_02_euclidean_ramsey_i', 1981, 1973, 'li-w+paul', 'erdos+montgomery+rothschild+spencer+straus', True, 'research', 'C', 'analogy between two colouring devices'),
    ('1976_04_distance_matrix', '1968_03_k_ary', 1976, 1968, 'edelberg+garey', 'wyner', False, 'research', 'C', "negative-type reading is the reader's, not the paper's"),
    ('2010_11_bus', '2002_06_interconnect_topology', 2010, 2002, 'cheng-c+wang-r+young-e', 'cheng-c+cheng-e+yao-b+zhou-f', True, 'research', 'C', 'wire vs path-length trade-off; thematic'),
    ('1975_03_prime_factors', '1966_02_information_symbols', 1975, 1966, 'erdos+ruzsa+straus', 'macwilliams', False, 'research', 'C', 'Lucas/Kummer carry criterion is classical'),
    ('1981_01_fault_free_tilings', '1972_01_frobenius', 1981, 1972, '-', 'erdos', False, 'expository', 'C', "Sylvester's two-generator semigroup is classical"),
    ('1975_05_multicolor', '1966_02_information_symbols', 1975, 1966, 'chung', 'macwilliams', True, 'research', 'C', 'uses only the existence of difference sets'),
    ('2011_01_bus', '2002_06_interconnect_topology', 2011, 2002, 'cheng-c+chou+wang-r+young-e+zhang', 'cheng-c+cheng-e+yao-b+zhou-f', True, 'research', 'C', 'as 2010_11'),
    ('1983_04_n_sphere_ramsey', '1973_02_euclidean_ramsey_i', 1983, 1973, '-', 'erdos+montgomery+rothschild+spencer+straus', True, 'research', 'D', 'Part I is reference [1]; the theorem overlap goes unremarked'),
    ('1987_04_ramsey_numbers', '1975_07_dense_paths', 1987, 1975, 'rodl', 'erdos+szemeredi', True, 'survey', 'C', "others' robustness results on a related object"),
    ('2018_09_tree_structures', '2006_10_parallel', 2018, 2006, 'cheng-c+kang+park+wang-x', 'cheng-c+zhu-h', True, 'survey', 'C', 'survey cites another Cheng-group paper; construction not reproduced'),
    ('2019_01_magic', '2007_01_elmsley', 2019, 2007, 'diaconis', 'diaconis', True, 'expository-research', 'C', 'points to the authors\' own book for shuffle theory'),
    ('1981_12_irregularities', '1968_01_modulo_1', 1981, 1968, 'chung', 'lint', True, 'research', 'C', 'different problem (arbitrary sequences)'),
    ('1982-TM_deadlock', '1969_07_bipartite', 1982, 1969, 'chen-m+rem', 'harper', True, 'tech-memo', 'C', "weighted Hall condition derived from Hall's theorem"),
    ('1978_15_combinatorial_scheduling', '1964_01_unit_fractions', 1978, 1964, '-', '-', True, 'survey', 'C', "popular chapter; reader's hypothesis"),
    ('1981_02_monochromatic_lines', '1966_02_information_symbols', 1981, 1966, 'li-w+paul', 'macwilliams', False, 'research', 'C', "Lucas's theorem, re-derived; classical"),
    ('1986_02_minimal_long_AP', '1971_01_monochromatic', 1986, 1971, 'nesetril', 'spencer', True, 'research', 'C', 'restricted-Ramsey thread; thematic'),
    ('pre_sequential', '2001_07_permutations', 2019, 2001, 'chung+diaconis', 'diaconis+holmes', True, 'research', 'D', 'cited as [7]'),
    ('2003_03_floorplan', '1982_04_tiling', 2003, 1982, 'chen-h+cheng-c+yao-b', 'chung+gilbert+lint+shearer', True, 'research', 'C', 'counts all mosaic floorplans; 1982 bounded simple tilings'),
    ('1993_05_steiner', '1972_12_minkowski', 1993, 1972, 'du+gao+liu+wan', 'witsenhausen+zassenhaus', True, 'research', 'C', 'same setting, different problem'),
    ('2018_04_Vancouver', '1994_01_juggling', 2018, 1994, 'chung', 'buhler+eisenbud+wright', True, 'research', 'C', 'drop statistic carried by the cited 1994 and 2004 papers'),
    ('2010_08_shuffling', '1983_05_shuffles', 2010, 1983, 'butler', 'diaconis+kantor', False, 'research', 'D', 'cited as [1] (for the definitions)'),
    ('2014_02_Steiner', '1985_07_minimum_spanning_tree', 2014, 1985, 'brazil+thomas+zachariasen', 'hell', True, 'survey', 'C', 'same historical sources; expository'),
    ('1996_05_integer_powers', '1964_04_polynomial', 1996, 1964, 'burr+erdos+li-w', '-', True, 'research', 'B', 'Thue-Morse signed differences make a polynomial constant'),
    ('2001_06_guessing_long', '1969_05_state_assignments', 2001, 1969, 'chung+leighton', 'friedman+ullman', True, 'research', 'A', 'same random construction, same 7/8, same 4/log2(8/7)'),
    ('2004_02_guessing', '1969_05_state_assignments', 2004, 1969, 'chung+lu', 'friedman+ullman', True, 'research', 'D', 'cites Friedman-Graham-Ullman 1969'),
    ('2014_02_Steiner', '1978_05_steiner_ladders', 2014, 1978, 'brazil+thomas+zachariasen', 'chung', True, 'survey', 'C', "Melzak's equilateral-point reduction is classical"),
    ('2018_07_floorplan', '1982_04_tiling', 2018, 1982, 'cheng-c+kane+kang+park+qiao+young-e', 'chung+gilbert+lint+shearer', True, 'research', 'C', 'as 2003_03, weaker'),
    ('2019_01_magic', '1983_05_shuffles', 2019, 1983, 'diaconis', 'diaconis+kantor', True, 'expository-research', 'C', "points to the authors' own book for shuffle theory"),
    ('2018_03_balanced', '1980_07_harmonious', 2018, 1980, 'chung+folkman', 'sloane', True, 'research', 'A', 'simple sum sequences = {0,1,2} mod 3, {0,1,2,4} mod 6 (K_n harmonious iff n<=4)'),
    ('2016_03_network-game', '1972_05_packing_bounds', 2016, 1972, 'hamilton+levavi+loh', '-', True, 'research', 'C', 'scheduling bound vs network-creation game; different games'),
    ('2018_01_nontransitive', '1971_02_tournament', 2018, 1971, 'buhler+hales', 'spencer', True, 'research', 'C', 'dice paper cites Bozoki; does not use 1971'),
    ('2015_04_egyptian', '1964_01_unit_fractions', 2015, 1964, 'butler+erdos', '-', True, 'research', 'B', 'clear denominators, then fill an interval with subset sums of products'),
]

CLASSES = 'ABCD'


def gap(r):
    return r[2] - r[3]


def bins(rows):
    out = Counter()
    for r in rows:
        g = gap(r)
        out['0-4' if g <= 4 else '5-9' if g <= 9 else '10-14' if g <= 14 else '15-29' if g <= 29 else '30+'] += 1
    return [(b, out[b]) for b in ('0-4', '5-9', '10-14', '15-29', '30+')]


def patterns(rows):
    n = len(rows)
    sh = sum(bool(set(r[4].split('+')) & set(r[5].split('+')) - {'-'}) for r in rows)
    hub = sum(r[6] for r in rows)
    esolo = sum(r[5] == '-' for r in rows)
    e60 = sum(r[3] < 1970 for r in rows)
    research = sum(r[7] == 'research' for r in rows)
    gs = [gap(r) for r in rows]
    return (f'n={n}  gap median {statistics.median(gs)} mean {statistics.mean(gs):.1f} max {max(gs)}\n'
            f'    bins {bins(rows)}\n'
            f'    share a coauthor {sh}/{n}  share a hub {hub}/{n}  earlier solo {esolo}/{n}  '
            f'earlier in 1960s {e60}/{n}  later is a research paper {research}/{n}')


# --- checks on the table itself
assert len(ROWS) == 62, len(ROWS)
assert len({(r[0], r[1]) for r in ROWS}) == 62, 'duplicate pair'
assert all(r[8] in CLASSES for r in ROWS)
assert all(gap(r) >= 0 for r in ROWS)
assert [gap(r) for r in ROWS] == sorted(gap(r) for r in ROWS), 'table should be in B-counts order (by gap)'

cnt = Counter(r[8] for r in ROWS)
print('Counts per class (62 pairs):')
for c, label in zip(CLASSES, ('same result/construction, uncited', 'same technique, uncited',
                              'related but different (weak)', 'actually cited')):
    print(f'  {c}  {cnt[c]:2d}  {label}')
assert sum(cnt.values()) == 62
print('Downgraded (C or D):', cnt['C'] + cnt['D'])

ab = [r for r in ROWS if r[8] in 'AB']
print('\nAll 62 pairs:  ', patterns(ROWS))
print('A+B pairs only:', patterns(ab))
print('\nA and B pairs (later <- earlier, gap):')
for r in sorted(ab, key=lambda r: (r[8], -gap(r))):
    print(f'  {r[8]}  {r[0]} <- {r[1]}  {gap(r):2d} y  later co: {r[4]}  earlier co: {r[5]}')

# the figures quoted in 04-forgotten.md
assert (cnt['A'], cnt['B'], cnt['C'], cnt['D']) == (4, 3, 50, 5)
assert statistics.median(gap(r) for r in ab) == 32
assert dict(bins(ab)) == {'0-4': 2, '5-9': 1, '10-14': 0, '15-29': 0, '30+': 4}
assert dict(bins(ROWS)) == {'0-4': 22, '5-9': 15, '10-14': 7, '15-29': 8, '30+': 10}
print('\nPASS: 62 pairs, A=4 B=3 C=50 D=5; A+B gap median 32, bins match the text')
