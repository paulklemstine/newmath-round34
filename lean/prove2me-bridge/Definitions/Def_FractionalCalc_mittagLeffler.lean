-- Prove2me bridge: copied verbatim from the Prove2me platform definition
-- FractionalCalc_mittagLeffler (theorem_id 0fc589d1-1414-4c5c-9823-b7c3531d049b)
-- https://prove2.me/api/v1/theorems/0fc589d1-1414-4c5c-9823-b7c3531d049b
-- source: F. G. Rodrigues & E. C. de Oliveira, Rev. Bras. Ens. Fís. 37(3), 3305 (2015), https://doi.org/10.1590/S1806-11173731842, §4 Eqs. (25)–(27) and §5.2; series representations as in Gorenflo–Kilbas–Mainardi–Rogosin (2014), reference [17] of the source (footnote 5).
import Mathlib
open Classical
namespace FractionalCalc
/-- Two-parameter Mittag-Leffler function `E_{α,β}(x) = ∑' k, x^k / Γ(α k + β)`. -/
noncomputable def mittagLeffler (α β : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / Real.Gamma (α * k + β)
/-- One-parameter Mittag-Leffler function `E_α(x) = E_{α,1}(x)`. -/
noncomputable def mittagLefflerOne (α : ℝ) (x : ℝ) : ℝ := mittagLeffler α 1 x
/-- Three-parameter (Prabhakar) Mittag-Leffler function. -/
noncomputable def prabhakar (α β γ : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (Finset.prod (Finset.range k) (fun j => γ + j)) * x ^ k / ((k.factorial : ℝ) * Real.Gamma (α * k + β))
end FractionalCalc