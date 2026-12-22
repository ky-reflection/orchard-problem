import Orchard.Lower
import Orchard.NineteenResult
import Orchard.NineteenChart
import Orchard.Sparse
import Orchard.NineteenRetention
import Orchard.Sylvester
import Orchard.SmallEven
import Orchard.NineteenOverlap
import Orchard.RowFamily
import Orchard.StripSystem
import Orchard.QuarterUpper
import Orchard.Restore
import Orchard.StarGroup
import Orchard.Polar
import Orchard.Chord
import Orchard.CubicUpper
import Orchard.SmallOdd
import Orchard.KMEquality
import Orchard.SpectrumUpper
import Orchard.Melchior
import Orchard.StripCover
import Orchard.StripRun
import Orchard.SmallDiagonal
import Orchard.KMBoundary
import Orchard.ArcShort
import Orchard.ArcCounterexample
import Orchard.Threshold
import Orchard.RestoreUpper
import Orchard.KMGraph
import Orchard.GateUpper
import Orchard.KMGraphBound
import Orchard.ArcCommon
import Orchard.WheelUpper
import Orchard.SwitchingRun
import Orchard.SmallDirections
import Orchard.GridUpper
import Orchard.SideUpper
import Orchard.FourCredit
import Orchard.PencilSpeed
import Orchard.PencilTotal
import Orchard.PencilSiteCount
import Orchard.WiringSeparation
import Orchard.QuadUpper
import Orchard.HotCredit
import Orchard.StripExteriorRows
import Orchard.PencilBound
import Orchard.OddHalf
import Orchard.WiringFan
import Orchard.MixedSmooth
import Orchard.DeepTables
import Orchard.ArcRangeWide
import Orchard.CrossTen
import Orchard.WiringSharp
import Orchard.CrossWidth
import Orchard.ReverseUpper
import Orchard.ArcRangeExact
import Orchard.ArcRangePivot
import Orchard.PencilAlignment
import Orchard.MutualBound

/-!
# The real orchard problem

`Orchard.cyclic_lower` gives a real witness for every positive size.
`Orchard.Nineteen.threshold_lower` gives an obstruction to starting the
formula below 20. `Orchard.Nineteen.best_retaining` fixes the maximum
at 55 among 20-point sets retaining at least 16 points of this example.
`Orchard.on_cubic_upper` and `Orchard.near_cubic_upper` give real upper
bounds on explicitly specified cubic regions. `Orchard.restored_cubic_upper`
adds the quarter and spectral regions. `Orchard.maximum_from_875`
proves the unrestricted maximum for every size from 875.
`Orchard.least_bounds` and `Orchard.least_le_875` put the least
threshold between 20 and that bound.
-/
