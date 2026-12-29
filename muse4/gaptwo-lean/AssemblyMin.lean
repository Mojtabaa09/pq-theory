-- AssemblyMin: Assembly.lean comment-stripped; hSig/hc1/hc2 = hSigmaC/hcast_qm1/hcast_q2mq. Uncompiled.
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
namespace GapTwoAssemblyScratch
section Assembly
variable {k q r e d C1 C2 H2 L L2 S : ℕ} {κ p1 p2 : ℂ}
variable (hSig : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ))
variable (hc1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1)
variable (hc2 : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ))

include hSig hc1 in theorem assembly_k0_a0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - (2 * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1

include hSig in theorem assembly_k0_tr0
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) + ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + (H2 : ℂ) + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) + (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
    - (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL

include hSig in theorem assembly_k0_tr1
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + (H2 : ℂ) - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
    + (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL

include hSig hc1 in theorem assembly_k1_beq
    (hS : 2 * (q : ℂ) * (S : ℂ)
    = 2 * (C1 : ℂ) + (-1 : ℂ) ^ r * ((q : ℂ) - 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (-1 : ℂ) ^ r * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * ((2 : ℂ) * κ * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (q : ℂ) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((-1 : ℂ) ^ r * (q : ℂ) * ((2 : ℂ) * κ * p1) - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) * hc1

include hSig in theorem assembly_k1_bne
    (hS : 2 * (q : ℂ) * (S : ℂ) = 2 * (C1 : ℂ) + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ)
    - (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (-1 : ℂ) ^ (r + 1) * (q : ℂ) * ((2 : ℂ) * κ * p1) + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (q : ℂ) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL

include hSig in theorem assembly_k2_ane
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL

include hSig hc1 hc2 in theorem assembly_k2_a0b0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
    + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q ^ 2 - q : ℕ) : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((2 : ℂ) * (q : ℂ) * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1) - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1 + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * p2) * hc2

include hSig hc1 in theorem assembly_k2_a0bne
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ) - (q : ℂ) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (q : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1

include hSig hc1 in theorem assembly_k3_b0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * p1
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((2 : ℂ) * (q : ℂ) * p1 - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) * hc1

include hSig in theorem assembly_k3_bne
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ)
    - (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ) * p1
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL

end Assembly

end GapTwoAssemblyScratch
