"""Reproduce the main conditional certificate. Standard Python plus NumPy and SciPy.

Quick verifies the numerical tables but skips the underlying allocations.
With no options this also regenerates all hulls and runs the independent flows.
Only the per-size audit reports are refreshed in place.
"""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',
                  NUMEXPR_NUM_THREADS='1')


def run(name, *args):
    print(f'\nChecking {name}',*args,flush=True)
    start=monotonic()
    subprocess.run([sys.executable, '-B', '-u', name+'.py', *args], cwd=ROOT, check=True)
    print(f'PASS {name} in {monotonic()-start:.1f}s', flush=True)


def allocations():
    checks=[('check_six','curves282.csv'), ('check_chains','curves_chains.csv'),
            ('check_mesh_profiles','curves_mesh.csv')]
    with TemporaryDirectory(prefix='orchard-',dir=ROOT) as d:
        for name,file in checks:
            target=Path(d)/file
            run(name,'--output',str(target))
            # The generated CSV uses a fixed encoding and LF endings.
            if target.read_bytes() != (ROOT/file).read_bytes():
                raise ArithmeticError(f'{name} did not reproduce {file}')
            print(file,sha256(target.read_bytes()).hexdigest(),flush=True)
    run('check_rates220')
    run('check_rates21')


def reverse():
    for name in ['audit_mesh_profiles','audit_chain_profiles','audit_range','audit_rates220','audit_rates21']:
        run(name)


def stitch():
    integers=[]
    records=0
    comparisons=0
    for name,start,stop in [('every-scale-n.csv',258,260),
                            ('every-credit-n.csv',261,266),
                            ('every-mesh-n.csv',267,269),
                            ('every-chain-n.csv',270,281),('every-n.csv',282,1399)]:
        with (ROOT/name).open(encoding='ascii',newline='') as f:
            rows=list(csv.DictReader(f))
        if [int(r['n']) for r in rows] != list(range(start,stop+1)):
            raise ArithmeticError(f'incomplete interval in {name}')
        for r in rows:
            if r['result']!='PASS' or Fraction(r.get('minimum_demand',r.get('min_demand')))<=0:
                raise ArithmeticError((name,r))
            integers.append(int(r['n']))
            records+=int(r.get('cases',r.get('largest_size_cases')))
            comparisons+=int(r.get('quadratics',r.get('comparisons')))
    if integers!=list(range(258,1400)):
        raise ArithmeticError('gap or duplicate')
    print('PASS every integer',min(integers),max(integers),len(integers),'sizes,',
          records,'size cases,',comparisons,'positive quadratics')
    print('The infinite tail and numerical theorem are checked separately by Lean.')


def quick():
    for name in ['check_determinant','check_corners6','audit_stars','audit_geometry','audit_augment',
                 'check_pentagon','audit_pentagon',
                 'check_chain_caps','audit_chain_caps','audit_near_scan',
                 'check_components','audit_components','chain_data',
                 'check_mesh_range','check_chain_range','check_all']:
        run(name)
    run('chain_data','--scale')
    run('check_mesh_range','--scale')
    run('audit_chain_range','--scale')
    run('chain_data','--credit')
    run('check_mesh_range','--credit')
    run('audit_chain_range','--credit')
    run('chain_data','--mesh')
    run('audit_chain_range','--mesh')
    run('audit_chain_range')
    run('audit_every_n')
    stitch()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part',choices=('quick','allocations','reverse','all'),default='all')
    part=parser.parse_args().part
    import numpy
    import scipy
    print('Python',sys.version.split()[0],'numpy',numpy.__version__,'scipy',scipy.__version__)
    for group in (quick,allocations,reverse):
        if part in ('all',group.__name__):
            group()
    print('PASS requested checks',part,flush=True)
