/-
  MatCli.Types.FactSet

  A "set of facts" used throughout the kernel.

  Semantically, this is a mathematical set (order/duplicates do not matter).
  For now we represent it as a `List Fact` and use membership/subset in `Prop`,
  which is already insensitive to order and duplicates.
-/
namespace MatCli.Types

universe u

/-- Fact state or premise set with list representation and set semantics. -/
abbrev FactSet (Fact : Type u) : Type u := List Fact

namespace FactSet

/-- Subset predicate (`P ⊆ F`). -/
abbrev Subset {Fact : Type u} (P F : FactSet Fact) : Prop := List.Subset P F

end FactSet
end MatCli.Types
