import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147523 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776462675312725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
