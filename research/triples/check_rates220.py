"""Additional linear rates for m=166..220 used only in the trial below 270."""
from check_six import L, CHECKS, S, cycles, other, rate, require, weight


def main():
    for a in range(166,221):
        for i in range(3):
            rows = weight(L.arc(a,i))
            L.allocate(rows, rate(a), 0, ('circle',a,i))
            CHECKS['circles'] += 1
        if a % 2 == 0:
            c = cycles(a//2)
            require(all(S*w <= rate(a)*j for j,w in c.items()), 'cycles', a)
            CHECKS['complete pairs'] += 1
        for kind, raw in other(a,False):
            L.allocate(weight(raw), rate(a), 0, (kind,a))
            CHECKS[kind] += 1
        if a % 10 == 0:
            print('through',a,dict(CHECKS),flush=True)
    print('additional linear rates',dict(CHECKS))


if __name__ == '__main__':
    main()
