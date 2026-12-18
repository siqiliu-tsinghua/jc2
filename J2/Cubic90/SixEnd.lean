module

public import J2.Cubic90.Six

/-! # Three sixfold roots force the third determinant past its degree -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

variable [CharZero K] [IsAlgClosed K]

theorem six_sites (h : Data90 P Q R f J) (o : Orbit f s 6) :
    Sites P Q s (fun _ => 35) 35 := by
  refine ⟨by decide,fun _ _ => le_rfl,?_,?_,?_⟩
  · intro z hz
    rw [h.first,order_pow h.monic.ne_zero,o.order z hz]; decide
  · intro z G i v hm hi hk hv
    refine light h (l := 3) ?_ hk (.inl ⟨rfl,hi⟩) hv
    by_cases hz : z = 0
    · rw [hz,o.origin]
    exact o.light _ hz hm
  intro z hz
  rw [h.first,order_pow h.monic.ne_zero,o.order z hz]
  exact six h (o.order z hz) o.origin

theorem track115 (g : Routed P Q H z 2 3 90 30 90 30 10 3 30 7 6 ⟨90,30,[]⟩) : False := by
  obtain ⟨s,o⟩ := orbit g.toBranch (.inl rfl)
  obtain ⟨_,_,_,_,h⟩ := Cover.full_coordinates g.toBranch (γ := 13) rfl rfl
  exact exclude_sites h (six_sites h o) (d := 2) o.card (n := 105)
    (by simp [o.card]) (j := 1182) (by simp [Fin.sum_univ_succ]) (by decide)

end J2.Cubic90
