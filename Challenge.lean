module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Erdős Problem 597 (Erdős–Hajnal Variant): Statement

Upstream:
- `FormalConjectures/ErdosProblems/597.lean` @ `6caac0dcc1e04503dacfeaec67d4ffb84e31b715`
- `FormalConjecturesForMathlib/SetTheory/Cardinal/SimpleGraph.lean` @ `6caac0dcc1e04503dacfeaec67d4ffb84e31b715`

Verbatim statement of `OrdinalCardinalRamsey` and `Erdos597.erdos_597.variants.erdos_hajnal`:
$\omega_1^2 \to (\omega_1 \cdot \omega, 3)^2$.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/--
This proposition asserts the ordinal Ramsey property `α → (β, c)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β`.
* There is a blue clique of cardinality `c`.
-/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  -- For any 2-coloring of `α`,
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    -- either there is a red `K_β`
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
   -- or there is a blue `K_c`.
    ∃ s, blue.IsClique s ∧ #s = c

namespace Erdos597

/--
Erdős and Hajnal proved that $\omega_1^2 \to (\omega_1 \omega, 3)^2$: in every red/blue
colouring of the edges of the complete graph on $\omega_1^2$ there is either a red clique
of order type $\omega_1 \cdot \omega$ or a blue triangle.
-/
theorem erdos_597.variants.erdos_hajnal :
    OrdinalCardinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) 3 := by
  sorry

end Erdos597
