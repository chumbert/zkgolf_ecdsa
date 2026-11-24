/-
# Copyright 2026 Google LLC.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
-/

import Solution.Projected.Gadgets
import Baseline.Projected.P256Bridge
import Baseline.Projected.AffineBridge
import ECDSA.EcdsaCircuit
import ECDSA.EC

namespace Solution.Projected

open Challenge.Specs.ECDSAP256

/-- P-256 curve coefficients. -/
abbrev curveA : Fp := params.a
abbrev curveB : Fp := params.b

/-! ## Evaluation lemma for addE lowering

The `addEParts` structure in Gadgets.lean captures exactly the computation of
Longfellow's `addE` for affine points (Z1 = Z2 = 1).

When both input points are affine (Z1 = Z2 = 1), Longfellow's `addE` formula
computes intermediate values that match our `addEParts` structure, and the final
X3, Y3, Z3 outputs are identical.

The proof is by direct expansion of both formulas and verification via `ring`.
-/

/-- Evaluation lemma: `addEParts` with correct products equals `addE`.
    
    For affine points P = (X1, Y1, 1) and Q = (X2, Y2, 1), with the five products
    t0 = X1*X2, t1 = Y1*Y2, t3p = (X1+Y1)*(X2+Y2), t4p = (X1+1)*(X2+1), t5p = (Y1+1)*(Y2+1),
    the `addEParts` computation produces the same result as Longfellow's `addE`.
-/
theorem addE_lowering_eval (X1 Y1 X2 Y2 : Fp) (t0 t1 t3p t4p t5p : Fp)
    (h_t0 : t0 = X1 * X2)
    (h_t1 : t1 = Y1 * Y2)
    (h_t3p : t3p = (X1 + Y1) * (X2 + Y2))
    (h_t4p : t4p = (X1 + 1) * (X2 + 1))
    (h_t5p : t5p = (Y1 + 1) * (Y2 + 1)) :
    let P := ({ X := X1, Y := Y1, Z := 1 } : ProjectivePoint Fp)
    let Q := ({ X := X2, Y := Y2, Z := 1 } : ProjectivePoint Fp)
    let parts := Gadgets.addEParts curveA curveB t0 t1 t3p t4p t5p
    (_root_.addE P Q params).X = parts.X3 ∧
    (_root_.addE P Q params).Y = parts.Y3 ∧
    (_root_.addE P Q params).Z = parts.Z3 := by
  intro P Q parts
  unfold parts at *
  unfold Gadgets.addEParts
  unfold _root_.addE
  
  -- Simplify using the hypotheses
  simp only [h_t0, h_t1, h_t3p, h_t4p, h_t5p]
  
  -- The three coordinates match by algebraic identity (ring)
  constructor
  · -- X coordinate
    simp only [Gadgets.AddEParts.X3]
    ring
  · constructor
    · -- Y coordinate
      simp only [Gadgets.AddEParts.Y3]
      ring
    · -- Z coordinate
      simp only [Gadgets.AddEParts.Z3]
      ring

/-! ## pointEquality ↔ IsPointEquality

The `IsPointEquality` predicate from Longfellow checks that a projective point
(X, Y, Z) corresponds to affine coordinates (px, py), i.e., X = Z * px and Y = Z * py.

The `pointEq` gadget in Gadgets.lean enforces exactly these constraints (via its
assertZero calls), so the two are equivalent.
-/

/-- The point equality constraint is equivalent to Longfellow's definition. -/
theorem pointEquality_iff (X Y Z px py : Fp) :
    IsPointEquality { X := X, Y := Y, Z := Z } px py ↔ (Z * px = X ∧ Z * py = Y) := by
  unfold IsPointEquality
  constructor
  · intro ⟨hx, hy⟩
    exact ⟨hx.symm, hy.symm⟩
  · intro ⟨hx, hy⟩
    exact ⟨hx.symm, hy.symm⟩

/-- Variant for AddEParts: the computed projective point satisfies IsPointEquality
    if and only if the coordinates match. -/
theorem addEParts_pointEquality_iff (parts : Gadgets.AddEParts Fp) (px py : Fp) :
    IsPointEquality { X := parts.X3, Y := parts.Y3, Z := parts.Z3 } px py ↔
    (parts.Z3 * px = parts.X3 ∧ parts.Z3 * py = parts.Y3) := by
  exact pointEquality_iff parts.X3 parts.Y3 parts.Z3 px py

end Solution.Projected
