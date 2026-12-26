import K23FiveData
import EightWeight
import K23TriangleNormalize
import EightResidualCuts
import K23TriangleShape
import EightFinal
import EightResidual
import K23Norm
import K23Blocks
import K23FixedSound
import Rainbow
import K23FiniteClose
import K23UniformEnvelope
import SixteenCheck
import EighteenCheck

-- Inspect the statement, the definitions it uses and its trusted dependencies.
#print K23.SharpThreshold
#print K23.Forced
#print K23.Balanced
#print K23.Rainbow
#check K23.sharp_threshold
#check K23.forced_all
#print axioms K23.sharp_threshold
#print axioms K23.forced_all
#print axioms K23.GeneralCycles.midrange
#print axioms K23.Grid.large
#check K23.reduction
#print axioms K23.Wedge.normalize_ordered
#print axioms K23.UniformEndpoint.envelope
#print axioms K23.GeneralCycles.sixteen_table
#print axioms K23.GeneralCycles.eighteen_table
#print axioms K23.GeneralCycles.sixteen_numeric
#print axioms K23.GeneralCycles.eighteen_numeric
#check K23.GeneralCycles.finish
#check K23.forced_six
#check K23.forced_eight
#check K23.forced_ten
#check K23.forced_twelve
#print axioms K23.forced_twelve
#check K23.forced_sixteen
#print axioms K23.forced_sixteen
#check K23.forced_eighteen
#print axioms K23.forced_eighteen
#check K23.forced_fourteen
#print axioms K23.forced_fourteen
#print axioms K23.forced_ten
#print axioms K23.forced_eight
#print axioms K23.Five.no_five_poles
#print axioms K23.forced_six
#print axioms K23.DegreeSix.certified_endpoint
#print axioms K23.Triangle.common
#print axioms K23.DegreeSix.endpoint_of_different
#print axioms K23.DegreeSix.makeEstimates
#print axioms K23.DegreeSix.paid_both
#print axioms K23.lower
#print axioms K23.parity
#print axioms K23.Cut.lowSplit
#print axioms K23.Trace.energy_sum
#print axioms K23.Paths.transfer
#print axioms K23.Triangle.low_triangle
#print axioms K23.Wedge.shared
#print axioms K23.DegreeSix.capProof
#print axioms Six.endpoints
#print axioms K23.DegreeSix.contradiction
#print axioms K23.reduction

#print axioms K23.DegreeSix.blocks_cover
#print axioms K23.DegreeSix.cycleBound
#print axioms K23.DegreeSix.energy_ge10
#print axioms K23.Wedge.arc_bound
#print axioms K23.Wedge.raw_dot_bound

#check K23.DegreeEight.degree_eight_of
#print axioms K23.DegreeEight.endpoints
#print axioms K23.DegreeEight.cycleBound
#print axioms K23.DegreeEight.residual_triangle
#print axioms K23.DegreeEight.degree_eight_of
#print axioms K23.Triangle.low_triangle_shape
#print axioms K23.DegreeEight.cut_mixture_bound
#check K23.DegreeEight.degree_eight_of_no_five
#print axioms K23.WeightedSupport.concentrate
#print axioms K23.DegreeEight.degree_eight_of_no_five
#print axioms K23.Five.certificates
#print axioms K23.PoleCertificates.rejects_low
