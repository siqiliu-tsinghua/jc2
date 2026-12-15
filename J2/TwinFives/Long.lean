module

public import J2.TwinFives.Short
public import J2.MomentOrder.Target

/-! # The integral crossing including the extremal contribution of the light roots -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

open MomentOrder
open scoped Classical

omit [CharZero K] [IsAlgClosed K] in
theorem unique_heavy (t : FullClass 2 3 20 4 20 6 10 4 P Q R f J)
    (hz : z ≠ 0) : f.rootMultiplicity z ≤ 4 := by
  rcases t.masses z with h|h
  · exact h
  have hc : (group f 10).card ≤ 1 := by have := t.count; omega
  exact (hz (Finset.card_le_one.mp hc z ((mem_group (by decide)).mpr h)
    0 ((mem_group (by decide)).mpr t.root))).elim

theorem long (t : FullClass 2 3 20 4 20 6 10 4 P Q R f J)
    (h : Pair P Q 3) (hi : i ≤ 25) (q : ℕ) : Value P (y K^q*Q) 20 384 i 0 := by
  have hh {j p : ℕ} {u : K} (hl : j ≤ 25) (hp : 2*j ≤ 44+3*p)
      (hv : Value (center 0 P) (y K^p*center 0 Q) 20 384 j u) : u = 0 := by
    have hw : Value P (y K^p*Q) 20 384 j u := by simpa [center] using hv
    refine h.prior hw (d := 2*j-44) ?_ (by omega) (by omega)
    rw [map_pow,show zoom 3 2 (y K) = x K^3*y K from subst_y _ _,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  apply t.value _ (by decide)
  refine quiet_of t.table (by decide) (by decide) t.source (by decide)
    (E' := 200) rfl (F' := 300) rfl (by decide) (by omega) ?_
  intro j hj hprev
  by_cases hlast : j = 25
  · subst j
    have hz : (border P).rootMultiplicity 0 = 20 := by
      rw [t.first,order_pow t.monic.ne_zero,t.root]
    refine sparse_target (ratio_of_source t.source) (by decide) t.table.monic.border_monic
      t.table.monic.border_degree hz (by decide) ?_ (by decide) (by decide) hprev
      (d := 2) (by decide) (fun p v hp => hh le_rfl (by omega))
    intro z hn
    have := unique_heavy t hn
    rw [t.first,order_pow t.monic.ne_zero]
    omega
  have hc : (group f 10).card ≤ 1 := by have := t.count; omega
  refine sparse_heavy t.first t.monic.ne_zero (by decide) t.source.single hc t.masses
    (w := j-22) (by omega) (by omega) (by decide) (by omega) ?_
  intro z hz p v hp hv
  have he : z = 0 := by_contradiction fun hn => by have := unique_heavy t hn; omega
  subst z
  exact hh (by omega) (by omega) hv

theorem long_column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 10) : False := by
  obtain ⟨U,V,R,f,J,t,hn⟩ := full_index h (γ := 6) rfl rfl (l := 4)
    (by decide) (by decide) (by decide +kernel) (i := 2) (by decide +kernel)
  obtain ⟨u,_,g⟩ := pair (t.at_zero t.root (by decide)) hn
    (by decide +kernel) (a := 3) (by decide +kernel) (by decide)
  have ht := t.shear (by decide : 0 < 1) (by decide) u
  apply g.test (by decide)
  intro j hj hj'
  interval_cases j
  · exact ⟨1,24,by decide,rfl,by decide,long ht g (by decide) _⟩
  · exact ⟨0,23,by decide,rfl,by decide,long ht g (by decide) _⟩
  · exact ⟨1,25,by decide,rfl,by decide,long ht g (by decide) _⟩

end J2.TwinFives
