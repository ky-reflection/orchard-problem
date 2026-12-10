# Additional SAT constraints for the distinct-neighbor charts

The shared cycle clauses can be rebuilt from saved incidence models
with `leave_log_sat.py --seed-cycles DIRECTORY`. The selected chart
must have the same labeled ordinary graph as the source models.
With `--cycle-third-options`, the clause requires one of the third
points for which the closed chart census does not apply whenever all
cycle incidences hold.

With `--closed-cycle-kernel`, the SAT instance constrains the product
of the two pencil involutions. Every alternating circuit with k rows
gives two k-cycles of the product. A qualifying chart cannot have a
3-cycle or a 4-cycle of the product, and the square can fix at most
four points. This leaves supports 8 and 2+6. The program checks the
complete archives for 2+3+3, 3+5, 4+4, 2+2+4, and 2+2+2+2 at both
singleton degrees before enabling these constraints.

`--ordered-chart --affine-signs` uses x=y+z, y, and z, and enforces
three-term Grassmann--Pluecker signs for each finite pivot and two
infinity points. The affine representatives are (y,z,1), and the
infinity representatives are (1,-1,0), (0,1,0), and (1,0,0).
The four charts of the exact 57-line configuration pass with their
actual projection comparisons, whose signs were checked by rational
intervals. These constraints are necessary conditions for a real
configuration. Bounded search status alone does not exclude an orbit.
