# Synthetic simulation data

`homogeneous_sims_v2.rds` is the completed simulation bundle for Figure 3 and the simulation tables.
It contains 340 design cells, 1,000 replications per cell, the configuration, deterministic cell seeds, source and runtime metadata, and arm-level and estimator-level summaries and diagnostics.
The data-generating process is specified in `code/homogeneous_sim.R`.
The bundle contains synthetic results rather than Facebook observations or aggregate application estimates.

No other data files are part of the public release.
Facebook application records, aggregate estimates, session-size distributions, and bootstrap outputs remain private.
The application analysis and Figure 2 cannot be regenerated from this repository.

Run the commands in the root README to render the distributed results or create an independent simulation checkpoint under `output/`.
