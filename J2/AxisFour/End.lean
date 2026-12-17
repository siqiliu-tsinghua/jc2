module

public import J2.AxisFour.Axis
public import J2.Path.Apply

/-! # A finite axis test for odd multiplicities on a crossing of ratio two to three -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}
variable {a b d e z : K} {P Q H : Plane K} {i j n u v D₀ m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}
variable [IsAlgClosed K] {g M l : ℕ}

def test (k m v : ℕ) (t : ℕ × List ℕ) : Bool :=
  decide (m-v*t.2.sum = k) && t.2.any fun i => decide (k.Coprime i)

theorem exclude (h : Branch P Q H z g 2 3 M m u v D₀ n l)
    (hk : k = 2 ∨ k = 4) (hd : D₀ = u*k) (hm : k < m)
    (hc : ((Sieve.Edge.mk M m u v D₀ n l).corners 2 3).all (test k m v) = true) :
    False := by
  classical
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := List.all_eq_true.mp hc _ (h.corners ho hz)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Opposite.masses_total] at ht
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp ht.2
  obtain ⟨w,hw,hw'⟩ := (Opposite.masses_mem L).mp hi
  have hw₀ : w ≠ 0 := by
    intro he
    subst w
    exact ho.orbits.nz ((mem_roots ho.orbits.ne).mp (Multiset.mem_toFinset.mp hw))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq w h.edge.pos
  have ha₀ : a ≠ 0 := by
    intro he
    exact hw₀ (by rw [← ha,he,zero_pow h.edge.pos.ne'])
  refine obstruction h hk hd ((h.column_mass ho).trans ht.1) hm (a := a) ?_
  rw [h.orbit_order ho ha₀,ha,hw']
  exact of_decide_eq_true he

theorem eleven (g : Routed P Q H z 2 3 84 28 84 28 7 2 28 5 11 ⟨84,28,[]⟩) : False := by
  exact exclude g.toBranch (k := 4) (.inr rfl) rfl (by decide) (by decide +kernel)

end J2.AxisFour
