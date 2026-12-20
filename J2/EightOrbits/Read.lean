module

public import J2.EightOrbits.Weight
public import J2.Cluster.Normalized

/-! # The four moments in the inner threefold chart -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

def moments (P Q : Plane K) (z : K) :=
  ∃ W : Plane K, border W = C z*X^3 ∧ ∀ j : ℕ, j ≤ 3 → AtIndex P (W^j*Q) 48 120 5 0

theorem Sheet.read (h : Sheet P Q f J z)
    (path : Shifts 2 3 3 24 (center z P) (center z Q) U V)
    (t : Tie U V 2 3 24 4 3) :
    moments (focus 4 3 48 U) (focus 4 3 72 V) z := by
  obtain ⟨A,hA,hp,hq⟩ := h.lower
  obtain ⟨B,hB⟩ := hA
  have hA : X^2 ∣ A := ⟨B,hB⟩
  obtain ⟨a,b,D,hD⟩ := digits B
  obtain ⟨c,T,ht⟩ := path.carry
  obtain ⟨W,hW,hw⟩ := target hA z c a b (zoom 4 3 T)
  refine ⟨W,hw,?_⟩
  intro j hj
  have hv := h.select hA hp hq hj (zero_weight (hB.trans (by rw [hD])) z c j)
    (level A z c a b j)
  have he : Residue.test 4 3 z c (zoom 4 3 T) (test A z c a b j) = x K^(12*j)*W^j := by
    rw [test,map_pow,hW,mul_pow,pow_mul]
  exact ht.descend hv (by decide) t.ap t.bp t.first t.second he (j := 5) (L := 120)
    (by norm_num; omega) (by norm_num; omega)

end J2.EightOrbits
