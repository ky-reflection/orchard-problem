# Search order for incidence certificates

The `--incidence-first` option checks short incidence rules and conic
obstructions before running the affine proof oracle. It retains the
affine oracle when those checks give no exclusion. The paired trial
replays the same saved models for each matching, then applies the same
per-matching model and conflict budgets. Its counts include clauses
rebuilt during the replay. The bounded trial measures search behavior.
