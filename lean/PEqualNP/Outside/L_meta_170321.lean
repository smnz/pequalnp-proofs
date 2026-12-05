import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170321_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (15987177093408345292 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170321_aux

theorem PEqualNP.Outside.L_meta_170321 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987177093408345292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_170321_aux.witness, PEqualNP.Outside.L_meta_170321_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_170321_aux.witness_eval⟩
