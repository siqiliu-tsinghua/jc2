module

public import J2.TwinFives.Pair
public import J2.MomentOrder.Column

/-! # The two conjugate tenfold centers at the full (70,30) crossing -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

open MomentOrder

omit [IsAlgClosed K] [CharZero K] in
theorem centered_parent {r D n : ℕ} (h : Parent P r D n) (hn : border P ≠ 0) (z : K) :
    Parent (center z P) r D n := by
  intro d e hd hh
  apply h _ _ hd
  intro t
  have he := hh (t-z)
  rw [border_center,order_comp hn (by simp),eval_add,eval_X,eval_C,sub_add_cancel] at he
  exact he

theorem short_pair (h : Chart P Q 2 3 10 3 10) (hn : Parent P 2 10 2) : Pair P Q 1 := by
  obtain ⟨z,hz,g⟩ := pair h hn (by decide +kernel) (a := 1) (by decide +kernel) (by decide)
  simpa [hz rfl,shiftY] using g

theorem short (t : FullClass 2 3 10 3 30 7 10 3 P Q R f J) (hn : Parent P 2 10 2)
    (hi : i ≤ 13) (q : ℕ) : Value P (y K^q*Q) 20 384 i 0 := by
  apply t.value _ (by decide)
  refine quiet t.table (by decide) (by decide) t.source (by decide)
    (E' := 400) rfl (F' := 600) rfl (by decide) (by omega) ?_
  intro j hj
  have hc : (group f 10).card ≤ 2 := by have := t.count; omega
  refine sparse_heavy t.first t.monic.ne_zero (by decide) t.source.single hc t.masses
    (w := 2*(j-11)) (by omega) (by omega) (by decide) (by omega) ?_
  intro z hz q v hq hv
  have g := short_pair (t.chart hz (by decide)) (centered_parent hn t.table.monic.border_ne z)
  refine g.prior hv (d := 2*(j-11)) ?_ (by omega) (by omega)
  rw [map_pow,show zoom 1 2 (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hq) _

theorem short_column (h : Branch P Q H z 100 2 3 70 30 5 2 10 3 10) : False := by
  obtain ⟨U,V,R,f,J,t,hn⟩ := full_index h (γ := 7) rfl rfl (l := 3)
    (by decide) (by decide) (by decide +kernel) (i := 2) (by decide +kernel)
  have g := short_pair (t.at_zero t.root (by decide)) hn
  apply g.test (by decide)
  intro j hj hj'
  interval_cases j
  · exact ⟨1,12,by decide,rfl,by decide,short t hn (by decide) _⟩
  · exact ⟨0,12,by decide,rfl,by decide,short t hn (by decide) _⟩
  · exact ⟨1,13,by decide,rfl,by decide,short t hn (by decide) _⟩

end J2.TwinFives
