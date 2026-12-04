import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145960 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060824453116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩], 9⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
