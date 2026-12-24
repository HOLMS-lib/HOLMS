import HOLMS.OpenDerivations.Examples
import HOLMS.OpenDerivations.NormalForm

/-!
# Open derivations: proofs and countermodels in one object

Entry point of the folder `HOLMS/OpenDerivations`, which studies open
derivations of the labelled calculi as proofs in progress and as countermodels
in progress at the same time. `HOLMS/OpenDerivations/README.md` presents the
ideas, the module map, the status of each result, and the open questions.

The folder is exploratory. It is not imported by `HOLMS`, because it depends on
`HOLMS.LabelledKSearch` and `HOLMS.LabelledKCompleteness`, which are not public
modules yet. To check it, run `lake build HOLMS.OpenDerivations`.
-/
