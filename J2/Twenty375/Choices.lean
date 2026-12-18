module

public import J2.CommonRow.Descendants

/-! # Possible multiplicities in the first integral split -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

theorem choices :
    (live 2 3 25 4 5 0 1 20).all (fun w =>
      decide (w.a = 1 ∧ w.b = 1 ∧ w.d = 5 ∧ w.e = 3 ∧
        (w.zero = 9 ∨ 9 ∈ w.orders) ∧ (w.zero = 9 ∨ w.zero ≤ 1)) &&
      w.orders.all fun t => decide (t = 9 ∨ t ≤ 1)) = true := by decide +kernel

theorem not_grid : Sieve.gridEnd 2 3 25 4 0 1 20 = false := by decide +kernel

end J2.Twenty375
