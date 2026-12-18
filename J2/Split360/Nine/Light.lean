module

public import J2.Split360.Nine.Deep

/-! # The light cluster contributes one or two polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

structure LightTerm (m k : ℕ) (P : Plane K) (e : K) : Prop where
  monic : MonicY P 6
  order : ∀ i : ℕ, k < i → i < 18 → X^(3*(k+1)) ∣ term m 6 P i
  last : (term m 6 P k).eval 0=e^k

theorem move_pad (h : x K^N ∣ P-Q) (p : K[X]) :
    x K^N ∣ translateY p P-translateY p Q := by
  have ht := map_dvd (translateY p) h
  rwa [map_pow,show translateY p (x K)=x K from subst_x ..,map_sub] at ht

theorem border_move (p : K[X]) (P : Plane K) :
    border (translateY p P)=(border P).comp (X+C (p.eval 0)) := by
  rw [translateY,border_subst,map_add,border_y,border_along]

variable [CharZero K]

theorem term_of_power (hm : 0<m) (hs : m*k=n) (hr : MonicY R k) (hi : i < 18) :
    term m n (R^m) i=coeffX (topY k R) i := by
  have ht := hr.pow m
  rw [← hs,term]
  apply coeffX_eq _ hi
  apply root_unique hm (root_border (top_border ht) m 18) (top_border hr)
  rw [← top_pow hr.bound]
  exact dvd_sub_comm.mp (root_pow hm (top_border ht) 18)

theorem light_term (hp : Bound (inward 3 1) P (-(18:ℤ))) (h : MonicY P 6)
    (hm : 0<m) (hs : m*k=6) (hk : k≤2) (p : K[X]) :
    LightTerm m k (translateY p P) (p.eval 0) := by
  obtain ⟨R,hr,he,ht⟩ := deep_approx hp h hm hs hk
  have hd := move_pad ht p
  rw [map_pow] at hd
  have hu (i : ℕ) (hi : i < 18) : X^(3*(k+1)) ∣ term m 6 (translateY p P) i-
      coeffX (topY k (translateY p R)) i := by
    rw [← term_of_power hm hs (move_monic hr p) hi]
    exact term_pad hd m 6 i
  refine ⟨move_monic h p,?_,?_⟩
  · intro i hi hn
    simpa only [top_high _ hi,sub_zero] using hu i hn
  have hw := X_pow_dvd_iff.mp (hu k (by omega)) 0 (by omega)
  rw [coeff_sub,sub_eq_zero,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,
    topRow (move_monic hr p).bound (by omega : k+0=k),slice_border,border_move,
    he,pow_comp,X_comp,coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add] at hw
  exact hw

end J2.Split360.Nine
