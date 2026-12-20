module

public import J2.TwinFifteen.Sharp
import J2.Minors.RankOne
import J2.MomentOrder.Ceiling

/-! # The sixth principal minor excludes the nineteenth route -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open Minors MomentOrder

theorem track19 (g : Routed P Q H z 2 3 102 30 42 15 3 1 3 2 8
    ⟨102,6,[(⟨102,30,4,1,6⟩,[15])]⟩) : False := by
  obtain ⟨U,V,f,J,w,h⟩ := TwinFifteen.scene g
  obtain ⟨R,ht⟩ := h.terms
  choose T hT using moment_table ht (by decide) (by decide)
  have hs := h.sharp (forward_table hT)
  have hh := ht.source h.source (by decide) (E' := 264) rfl (F' := 396) rfl
  have hd := principal_degree ht hT (by decide) (k := 155) rfl (ratio_of_source hh)
    (by decide) (h := 6) (d := 129) (N := 1080) (by rw [principal_indices]) (by decide)
  exact absurd ((le_natDegree_of_ne_zero hs.2).trans hd) (by decide)

end J2.ThreeNinetyEight
