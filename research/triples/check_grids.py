"""Extend the complete-grid alternatives to 53 and 54."""
from pathlib import Path
import csv
from check_four import families,combine,prune
from check_318 import read_csv


def main():
    base=read_csv('curves318.csv')
    extra=[]
    for a,cyc,bound,full in families(range(53,60)):
        if a>54:break
        if a>=53:
            extra.extend((a,cyc,m,w) for m,w in prune(combine(a,bound,full)))
    data=sorted([r for r in base if r[0] not in (53,54)]+extra)
    with Path(__file__).with_name('curves294.csv').open('w',newline='',encoding='ascii') as f:
        z=csv.writer(f,lineterminator='\n')
        z.writerow(['size','closed','occurrences','directions'])
        z.writerows(data)
    print('extended grids',len(extra),'records and',len(data),'in all')


if __name__=='__main__':
    main()
