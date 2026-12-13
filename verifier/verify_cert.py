#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Verifier for the Inducibility of T_11 (I(T_11) = 3/20).

Uses ONLY Python standard library exact integer and rational arithmetic (fractions.Fraction).
Independently verifies:
  1. All 456 unlabeled 7-vertex tournaments are distinct and match the certificate host table.
  2. All 15 typed flag-algebra blocks and manifestly PSD integer Gram matrices G_b = sum_r v_r v_r^T.
  3. The exact order-7 flag-algebra stability inequality on all 456 hosts:
       E_Y[8*bad_v + 50*bad_arc + 140*bal] + mu * (p(T_11) - 3/20) + SOS <= 4396693559 / 900000000000,
     which yields conditional bound 4396693559 / 135000000000 < 1/30 when p(T_11) >= 3/20.
  4. The exact 24/49 pair-counting bound for 2-bad-arc 5-subsets.
  5. The exact 5-orbit non-P_7 degree-2 Bernstein bounds on [0, 1]^7 (including 1-1-1-1, 2-1-1, 2-2=0, 3-1, 4-0).
"""
import json
from math import comb, perm
import os
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations


def decode_adj(n, mask):
    adj = [[0] * n for _ in range(n)]
    b = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (mask >> b) & 1:
                adj[i][j] = 1
            else:
                adj[j][i] = 1
            b += 1
    return adj


def canon_typed(n, adj, t):
    if n <= t + 1:
        return tuple(adj[i][j] for i in range(n) for j in range(n))
    colors = list(range(t)) + [t] * (n - t)
    for _ in range(n):
        sigs = []
        for v in range(t, n):
            neigh = sorted((adj[v][u], adj[u][v], colors[u]) for u in range(n) if u != v)
            sigs.append((colors[v], tuple(neigh)))
        uniq = sorted(set(sigs))
        imap = {s: t + i for i, s in enumerate(uniq)}
        nc = colors[:t] + [imap[s] for s in sigs]
        if nc == colors:
            break
        colors = nc
    groups = {}
    for v in range(t, n):
        groups.setdefault(colors[v], []).append(v)
    glist = [groups[k] for k in sorted(groups)]
    best = None

    def rec(gi, pref):
        nonlocal best
        if gi == len(glist):
            cand = tuple(adj[pref[i]][pref[j]] for i in range(n) for j in range(n))
            if best is None or cand < best:
                best = cand
            return
        for p in permutations(glist[gi]):
            rec(gi + 1, pref + list(p))

    rec(0, list(range(t)))
    return best


def reject_noninteger(token):
    raise ValueError(f"Expected an integer, got {token}")


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate certificate field")
    return obj


def main():
    t0 = time.time()
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cert_path = os.path.join(repo_root, "certs", "t11_stability_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f, parse_float=reject_noninteger, parse_constant=reject_noninteger,
                         object_pairs_hook=unique_fields)

    scale = cert["scale"]
    lcm_den = cert["lcm_den"]
    wv, wa, wb = cert["weights"]
    mu_num = cert["mu_num"]
    bound_num = cert["bound_num"]
    bound_den = cert["bound_den"]

    if (wv, wa, wb) != (8, 50, 140):
        raise ValueError('Check failed: (wv, wa, wb) == (8, 50, 140)')
    if lcm_den != 35280:
        raise ValueError('Check failed: lcm_den == 35280')
    if bound_den != lcm_den * scale * scale:
        raise ValueError('Check failed: bound_den == lcm_den * scale * scale')
    if type(mu_num) is not int or mu_num < 0:
        raise ValueError("mu_num must be a nonnegative integer")
    if scale <= 0:
        raise ValueError("scale must be positive")
    exact_frac = Fraction(bound_num, bound_den)
    if exact_frac != Fraction(4396693559, 900000000000):
        raise ValueError("Published stability bound mismatch")
    cond_frac = exact_frac / Fraction(3, 20)
    if cond_frac >= Fraction(1, 30):
        raise ValueError(f"Conditional bound {cond_frac} >= 1/30")

    # 1. Verify all 456 unlabeled 7-vertex tournaments are distinct
    hosts_adj = [decode_adj(7, m) for m in cert["hosts_bitmask"]]
    if len(hosts_adj) != 456:
        raise ValueError('Check failed: len(hosts_adj) == 456')
    if len(set((canon_typed(7, a, 0) for a in hosts_adj))) != 456:
        raise ValueError('Check failed: len(set(canon_typed(7, a, 0) for a in hosts_adj)) == 456')
    print(f"[PASS 1/5] Verified 456 distinct unlabeled 7-vertex tournaments ({time.time() - t0:.2f}s)")

    # 2. Verify P_7, T_11 properties, |Aut(T_11)| = 1, and primeness
    p7 = [[1 if (j - i) % 7 in (1, 2, 4) else 0 for j in range(7)] for i in range(7)]
    ref_t11 = [[p7[i][j] for j in range(5)] for i in range(5)]
    perms5 = list(permutations(range(5)))
    auts = sum(
        1
        for p in perms5
        if all(ref_t11[p[a]][p[b]] == ref_t11[a][b] for a in range(5) for b in range(5))
    )
    if auts != 1:
        raise ValueError('Check failed: auts == 1')
    for sz in (2, 3, 4):
        for mod in combinations(range(5), sz):
            mod_set = set(mod)
            is_mod = all(
                len({ref_t11[u][v] for u in mod}) == 1
                for v in range(5)
                if v not in mod_set
            )
            if is_mod:
                raise ValueError(f"Non-trivial module {mod} found!")

    def is_t11_5(adj):
        for p in perms5:
            if all(adj[p[a]][p[b]] == ref_t11[a][b] for a in range(5) for b in range(a + 1, 5)):
                return True
        return False

    p7_t11_count = sum(
        1
        for sub in combinations(range(7), 5)
        if is_t11_5([[p7[sub[a]][sub[b]] for b in range(5)] for a in range(5)])
    )
    if p7_t11_count != 21:
        raise ValueError('Check failed: p7_t11_count == 21')
    print(f"[PASS 2/5] Verified |Aut(T_11)| = 1, T_11 prime, #(T_11, P_7) = 21 ({time.time() - t0:.2f}s)")

    # 3. Independently compute obj_num & phi_num on all 456 hosts and verify exact PSD SOS certificate
    sig_to_part = [None] * 32
    for i in range(5):
        for bit_i in (0, 1):
            sig = sum(((bit_i if j == i else p7[i][j]) << j) for j in range(5))
            if sig_to_part[sig] is not None:
                raise ValueError('Check failed: sig_to_part[sig] is None')
            sig_to_part[sig] = i
    for i in (5, 6):
        sig = sum((p7[i][j] << j) for j in range(5))
        if sig_to_part[sig] is not None:
            raise ValueError('Check failed: sig_to_part[sig] is None')
        sig_to_part[sig] = i

    obj_num = []
    phi_num = []
    for h in hosts_adj:
        tc = bv = ba = bal = 0
        for u in range(7):
            for v in range(u + 1, 7):
                s = [w for w in range(7) if w != u and w != v]
                found = None
                for p in perms5:
                    y = [s[p[k]] for k in range(5)]
                    if all(h[y[a]][y[b]] == ref_t11[a][b] for a in range(5) for b in range(a + 1, 5)):
                        found = y
                        break
                if found is not None:
                    tc += 1
                    pu = sig_to_part[sum(h[u][found[j]] << j for j in range(5))]
                    pv = sig_to_part[sum(h[v][found[j]] << j for j in range(5))]
                    gu = 1 if pu is not None else 0
                    gv = 1 if pv is not None else 0
                    bv += (1 - gu) + (1 - gv)
                    if pu is not None and pv is not None and pu != pv and h[u][v] != p7[pu][pv]:
                        ba += 1
                    same = 1 if (pu is not None and pu == pv) else 0
                    bal += 14 * same - 2 * (gu + gv) + 2
        obj_num.append(tc)
        phi_num.append(7 * wv * bv + 14 * wa * ba + wb * bal)

    blocks = cert["blocks"]
    if len(blocks) != 15:
        raise ValueError('Check failed: len(blocks) == 15')
    block_grams = []
    block_fmaps = []
    block_sigmas = []
    for blk in blocks:
        t, m = blk["t"], blk["m"]
        if (t, m) not in {(1, 4), (3, 5), (5, 6)}:
            raise ValueError("Unexpected flag dimensions")
        # Choose the ordered type vertices, then one half of the remainder.
        if blk["denom"] != perm(7, t) * comb(7 - t, m - t):
            raise ValueError("Invalid flag sampling denominator")
        d = len(blk["flag_masks"])
        sa = decode_adj(t, blk["sigma_mask"])
        fmap = {}
        for fi, fm in enumerate(blk["flag_masks"]):
            fa = decode_adj(m, fm)
            for i in range(t):
                for j in range(t):
                    if fa[i][j] != sa[i][j]:
                        raise ValueError('Check failed: fa[i][j] == sa[i][j]')
            fc = canon_typed(m, fa, t)
            if fc in fmap:
                raise ValueError('Check failed: fc not in fmap')
            fmap[fc] = fi
        G = [[0] * d for _ in range(d)]
        for vec in blk["vecs"]:
            if len(vec) != d:
                raise ValueError('Check failed: len(vec) == d')
            for i in range(d):
                vi = vec[i]
                if vi != 0:
                    for j in range(d):
                        G[i][j] += vi * vec[j]
        block_grams.append(G)
        block_fmaps.append(fmap)
        block_sigmas.append((t, m, blk["denom"], sa))

    s2 = scale * scale
    max_acc = None
    for hi, h in enumerate(hosts_adj):
        acc = phi_num[hi] * 120 * s2 + mu_num * (obj_num[hi] * 20 - 63) * 84
        for bi in range(15):
            t, m, denom, sa = block_sigmas[bi]
            fmap = block_fmaps[bi]
            G = block_grams[bi]
            s = m - t
            mult = lcm_den // denom
            if mult * denom != lcm_den:
                raise ValueError('Check failed: mult * denom == lcm_den')
            dot = [0]

            def enum_phi(phi, um):
                idx = len(phi)
                if idx == t:
                    rem = [v for v in range(7) if not ((um >> v) & 1)]
                    for v1 in combinations(rem, s):
                        verts1 = phi + list(v1)
                        i1 = fmap[
                            canon_typed(
                                m,
                                [[h[verts1[a]][verts1[b]] for b in range(m)] for a in range(m)],
                                t,
                            )
                        ]
                        rem2 = [x for x in rem if x not in v1]
                        for v2 in combinations(rem2, s):
                            verts2 = phi + list(v2)
                            i2 = fmap[
                                canon_typed(
                                    m,
                                    [[h[verts2[a]][verts2[b]] for b in range(m)] for a in range(m)],
                                    t,
                                )
                            ]
                            dot[0] += G[i1][i2]
                    return
                for v in range(7):
                    if (um >> v) & 1:
                        continue
                    if all(h[v][phi[j]] == sa[idx][j] for j in range(idx)):
                        enum_phi(phi + [v], um | (1 << v))

            enum_phi([], 0)
            acc += mult * dot[0]
        if acc > bound_num:
            raise ValueError(f"Host {hi} failed: {acc} > {bound_num}")
        if max_acc is None or acc > max_acc:
            max_acc = acc

    if max_acc != bound_num:
        raise ValueError('Check failed: max_acc == bound_num')
    print(
        f"[PASS 3/5] Verified all 456 hosts in exact integer arithmetic: "
        f"bound = {exact_frac}, cond = {cond_frac} < 1/30 ({time.time() - t0:.2f}s)"
    )

    # 4. Verify the 24/49 pair bound
    max_49 = 0
    for j in range(1, 7):
        for k in range(7):
            if k == j:
                continue
            for m3 in range(8):
                e_vu = (m3 >> 0) & 1
                e_vb = (m3 >> 1) & 1
                e_ub = (m3 >> 2) & 1
                cnt = 0
                for pc in range(7):
                    for pd in range(7):
                        parts = [0, j, k, pc, pd]
                        free_pairs = [
                            (a, b)
                            for a in range(5)
                            for b in range(a + 1, 5)
                            if not (a < 3 and b < 3) and parts[a] == parts[b]
                        ]
                        ok = False
                        for fm in range(1 << len(free_pairs)):
                            adj = [[0] * 5 for _ in range(5)]
                            adj[0][1] = e_vu
                            adj[1][0] = 1 - e_vu
                            adj[0][2] = e_vb
                            adj[2][0] = 1 - e_vb
                            adj[1][2] = e_ub
                            adj[2][1] = 1 - e_ub
                            for a in range(5):
                                for b in range(a + 1, 5):
                                    if a < 3 and b < 3:
                                        continue
                                    if parts[a] != parts[b]:
                                        adj[a][b] = p7[parts[a]][parts[b]]
                                        adj[b][a] = 1 - adj[a][b]
                            for bi, (a, b) in enumerate(free_pairs):
                                bit = (fm >> bi) & 1
                                adj[a][b] = bit
                                adj[b][a] = 1 - bit
                            if is_t11_5(adj):
                                ok = True
                                break
                        if ok:
                            cnt += 1
                if cnt > max_49:
                    max_49 = cnt
    if max_49 != 24:
        raise ValueError('Check failed: max_49 == 24')
    print(f"[PASS 4/5] Verified exact 24/49 pair-counting bound (max = {max_49}/49) ({time.time() - t0:.2f}s)")

    # 5. Verify exact 5-orbit non-P_7 degree-2 Bernstein bounds (all 5 partition types!)
    d4_terms = []
    for quad in combinations(range(7), 4):
        gms = []
        for bits in range(16):
            adj = [[0] * 5 for _ in range(5)]
            for x in range(4):
                for y in range(4):
                    adj[x][y] = p7[quad[x]][quad[y]]
            for x in range(4):
                if (bits >> x) & 1:
                    adj[4][x] = 1
                else:
                    adj[x][4] = 1
            if is_t11_5(adj):
                gms.append(bits)
        d4_terms.append((quad, gms))

    t211_A = [[] for _ in range(7)]
    t211_B = [[] for _ in range(7)]
    for r in range(7):
        others = [x for x in range(7) if x != r]
        for a, b in combinations(others, 2):
            for ba in (0, 1):
                for bb in (0, 1):
                    for b1, b2 in [(1, 0), (0, 1)]:
                        adj = [[0] * 5 for _ in range(5)]
                        adj[0][1] = 1
                        for u_idx in (0, 1):
                            adj[u_idx][2] = p7[r][a]
                            adj[2][u_idx] = 1 - p7[r][a]
                            adj[u_idx][3] = p7[r][b]
                            adj[3][u_idx] = 1 - p7[r][b]
                        adj[2][3] = p7[a][b]
                        adj[3][2] = 1 - p7[a][b]
                        for idx, bit in [(0, b1), (1, b2), (2, ba), (3, bb)]:
                            adj[4][idx] = bit
                            adj[idx][4] = 1 - bit
                        if is_t11_5(adj):
                            if (b1, b2) == (1, 0):
                                t211_A[r].append((a, b, ba, bb))
                            else:
                                t211_B[r].append((a, b, ba, bb))

    POW3 = [3 ** i for i in range(7)]

    def add_rank1(B, coeff, factors):
        active = sorted(factors.keys())
        inactive = [c for c in range(7) if c not in factors]
        act_items = [(0, coeff)]
        for c in active:
            v = factors[c]
            s = POW3[c]
            nxt = []
            for idx, val in act_items:
                if v[0] != 0:
                    nxt.append((idx, val * v[0]))
                if v[1] != 0:
                    nxt.append((idx + s, val * v[1]))
                if v[2] != 0:
                    nxt.append((idx + 2 * s, val * v[2]))
            act_items = nxt
        inact_offs = [0]
        for c in inactive:
            s = POW3[c]
            inact_offs = [o + k * s for o in inact_offs for k in (0, 1, 2)]
        for idx, val in act_items:
            for o in inact_offs:
                B[idx + o] += val

    def max_quad_01(A, B, C):
        if C == 0 or abs(A - B) >= C:
            return A if A >= B else B
        return (A + B) / 2 + C / 4 + (A - B) * (A - B) / (4 * C)

    def bern2_p2q(a, b):
        def Q(p):
            return ((a + b) * p - a * b) * (1 - p)

        qa, qb, qm = Q(a), Q(b), Q((a + b) / 2)
        return (qa, 2 * qm - (qa + qb) / 2, qb)

    def bern2_pq2(a, b):
        v0, v1, v2 = bern2_p2q(1 - b, 1 - a)
        return (v2, v1, v0)

    for rep in (0, 1, 3, 7, 13):
        box = [
            (Fraction(1, 2), Fraction(1)) if ((rep >> j) & 1) else (Fraction(0), Fraction(1, 2))
            for j in range(7)
        ]
        u_p = [(a, (a + b) / 2, b) for a, b in box]
        u_q = [(1 - a, 1 - (a + b) / 2, 1 - b) for a, b in box]
        u_pq = [(a * (1 - a), (a * (1 - b) + b * (1 - a)) / 2, b * (1 - b)) for a, b in box]
        u_p2q = [bern2_p2q(a, b) for a, b in box]
        u_pq2 = [bern2_pq2(a, b) for a, b in box]

        D4 = [Fraction(0)] * (3 ** 7)
        for quad, gms in d4_terms:
            for bits in gms:
                fac = {
                    quad[x]: (u_p[quad[x]] if ((bits >> x) & 1) else u_q[quad[x]])
                    for x in range(4)
                }
                add_rank1(D4, Fraction(24), fac)
        F40 = [Fraction(0)] * (3 ** 7)
        for r in range(7):
            add_rank1(F40, Fraction(4), {r: u_pq[r]})
        Ar = [[Fraction(0)] * (3 ** 7) for _ in range(7)]
        Br = [[Fraction(0)] * (3 ** 7) for _ in range(7)]
        Cr = [[Fraction(0)] * (3 ** 7) for _ in range(7)]
        for r in range(7):
            for a, b, ba, bb in t211_A[r]:
                add_rank1(Ar[r], Fraction(24), {r: u_pq[r], a: u_p[a] if ba else u_q[a], b: u_p[b] if bb else u_q[b]})
            for a, b, ba, bb in t211_B[r]:
                add_rank1(Br[r], Fraction(24), {r: u_pq[r], a: u_p[a] if ba else u_q[a], b: u_p[b] if bb else u_q[b]})
            for r2 in range(7):
                if r2 == r:
                    continue
                if p7[r][r2] == 1:
                    add_rank1(Cr[r], Fraction(24), {r: u_p2q[r], r2: u_q[r2]})
                else:
                    add_rank1(Cr[r], Fraction(24), {r: u_pq2[r], r2: u_p[r2]})
        mx = max(
            D4[i] + F40[i] + sum(max_quad_01(Ar[r][i], Br[r][i], Cr[r][i]) for r in range(7))
            for i in range(3 ** 7)
        )
        if mx >= Fraction(309, 1):
            raise ValueError(f"Non-P7 orbit {rep} exceeded 309: {mx}")

    print(f"[PASS 5/5] Verified all 5 non-P_7 Bernstein orbits strictly below 309/2401 ({time.time() - t0:.2f}s)")
    print("\nALL CHECKS PASSED (100% EXACT RATIONAL ARITHMETIC, ZERO FLOATS).")


if __name__ == "__main__":
    main()
