"""Independent brute subset enumeration and offline CLI regressions."""
from fractions import Fraction as Q
from itertools import combinations, product as cartesian
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import triangular_mobius_profiles as t


def compositions(n, k):
    for cuts in combinations(range(1, n), k-1):
        points = (0, *cuts, n)
        yield tuple(Q(b-a,n) for a,b in zip(points, points[1:]))


def brute(a, b, kernel=t.quadratic):
    result = Q(0)
    for mask in range(1 << len(a)):
        u = sum((x for i,x in enumerate(a) if mask & (1<<i)), Q(0))
        for mark in range(1 << len(b)):
            v = sum((x for i,x in enumerate(b) if mark & (1<<i)), Q(0))
            # Deliberately independent of the production half_cut and aggregation.
            if u+v <= 1:
                result += (-1)**(mask.bit_count()+mark.bit_count())*kernel(u,v) / (2 if u+v == 1 else 1)
    return result


class TestProfiles(unittest.TestCase):
    def test_complement_and_boundary(self):
        for n in range(1, 11):
            for j in range(2*n+1):
                x=Q(j,n)
                self.assertEqual(t.half_cut(x)+t.half_cut(2-x), 1)
        self.assertEqual(t.half_cut(Q(1)), Q(1,2))

    def test_exhaustive_profiles(self):
        profiles=[(Q(1),)]
        for k in range(2,5):
            profiles.extend(compositions(7,k))
        for a,b in cartesian(profiles, repeat=2):
            w=t.signed_weight(a,b)
            self.assertEqual(w, brute(a,b))
            self.assertEqual(w,t.signed_weight(b,a))
            if len(a)==len(b)==1:
                self.assertEqual(w,1)
            elif min(len(a),len(b))==1 or (len(a)+len(b))%2==0:
                self.assertEqual(w,0)
            else:
                self.assertEqual(t.signed_weight(a,b,t.linear),0)
                self.assertEqual(w,2*t.signed_weight(a,b,t.product))

    def test_high_counts(self):
        for r,s in cartesian(range(1,9),repeat=2):
            a,b=(Q(1,r),)*r,(Q(1,s),)*s
            v=t.signed_weight(a,b)
            if r==s==1:
                self.assertEqual(v,1)
            elif min(r,s)==1 or (r+s)%2==0:
                self.assertEqual(v,0)

    def test_two_three_piecewise(self):
        for a in [Q(j,10) for j in range(1,6)]:
            for b in compositions(10,3):
                self.assertEqual(t.signed_weight((a,1-a),b),
                                 2*t.two_three_weight(a,b[0],b[1]))
        self.assertEqual(t.signed_weight((Q(1,2),)*2,(Q(1,3),)*3),2)

    def test_general_symmetric_barrier(self):
        kernels=[lambda u,v:u*v, lambda u,v:u*v*(u+v),
                 lambda u,v:u*v*(1-3*u*v), lambda u,v:-u*v,
                 lambda u,v:u*v*(u*u+v*v-1)]
        for g,k in cartesian(kernels,range(3,31)):
            values,expected=t.barrier_grid(k,g)
            self.assertEqual(sum(values),expected)
            a=Q(1,k)
            self.assertEqual(t.profile_response(a,a,g),g(a,a))
            for j,value in enumerate(values,1):
                b=(Q(j,k),a,1-Q(j,k)-a)
                self.assertEqual(value,brute((a,1-a),b,g))
            if expected>0:
                self.assertTrue(any(v>0 for v in values))

    def test_invalid(self):
        for p in [(),(Q(0),Q(1)),(Q(2),),(Q(-1),Q(2))]:
            with self.assertRaises(ValueError): t.validate(p)
        with self.assertRaises(ValueError): t.barrier_grid(2)

    def test_cli(self):
        script=ROOT/'scripts'/'triangular_mobius_profiles.py'
        out=subprocess.run([sys.executable,str(script),'profile','--left','1/2','1/2',
                            '--right','1/3','1/3','1/3'],capture_output=True,text=True,check=True)
        self.assertEqual(json.loads(out.stdout)['quadratic'],'2')
        out=subprocess.run([sys.executable,str(script),'barrier','--k','7'],
                           capture_output=True,text=True,check=True)
        obj=json.loads(out.stdout)
        self.assertEqual(obj['sum'],obj['expected'])
        self.assertTrue(obj['positive_indices'])
        bad=subprocess.run([sys.executable,str(script),'profile','--left','1/2','--right','1'],capture_output=True)
        self.assertNotEqual(bad.returncode,0)

    def test_cli_malformed_rationals(self):
        script = ROOT / 'scripts' / 'triangular_mobius_profiles.py'
        for left, right in [('1/0', '1'), ('1', '1/0'), ('nope', '1')]:
            with self.subTest(left=left, right=right):
                bad = subprocess.run([sys.executable, str(script), 'profile',
                                      '--left', left, '--right', right],
                                     capture_output=True, text=True)
                self.assertEqual(bad.returncode, 2)
                self.assertIn('invalid rational', bad.stderr)
                self.assertNotIn('Traceback', bad.stderr)
                self.assertEqual(bad.stdout, '')


if __name__=='__main__':
    unittest.main()
