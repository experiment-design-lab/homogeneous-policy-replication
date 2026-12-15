module

import HomogeneousPolicy

/-!
Inspect the public concrete-law theorem types.
The checker rejects a normalization-certificate hypothesis in these types.
-/

#check @HomogeneousPolicy.concrete_dirichlet_assignment_mass_sum
#check @HomogeneousPolicy.concrete_dirichlet_assignment_mass_nonneg
#check @HomogeneousPolicy.concrete_dirichlet_posterior_mean
#check @HomogeneousPolicy.concrete_dirichlet_conditional_exposure
#check @HomogeneousPolicy.concrete_balanced_dirichlet_exposure
#check @HomogeneousPolicy.concrete_dirichlet_exposure_bias
