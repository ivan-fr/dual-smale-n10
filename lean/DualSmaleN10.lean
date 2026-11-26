/-
  DualSmaleN10.lean

  Root library module importing all 5 formalization modules for the Dual Smale Mean Value
  Conjecture at degree n = 10 (breaking the P(zeta_1) = 0 interior-zero threshold):
    1. DualSmaleN10.GraceWalshSzego      -- Laguerre polar derivative + GWS on unit, origin & off-center closed disks
    2. DualSmaleN10.PolynomialReduction  -- Exact integer identities [1260,-420,210,-126,84,-60,45,-35,28] / 252
    3. DualSmaleN10.InversionGWS         -- Stage 1d-1 Q_2 Inversion GWS + Stage 1d-2 Theorem 2 spread inequality
    4. DualSmaleN10.LocalMinimum         -- Universal strict local minimum (all n >= 3) + Stage 0 local ball (DELTA = 1/10)
    5. DualSmaleN10.IntervalSoundness    -- Soundness of McCormick, polar-sector-in-disk, SafeQBoxes, combo & splitting rules
-/

import DualSmaleN10.GraceWalshSzego
import DualSmaleN10.PolynomialReduction
import DualSmaleN10.InversionGWS
import DualSmaleN10.LocalMinimum
import DualSmaleN10.IntervalSoundness
