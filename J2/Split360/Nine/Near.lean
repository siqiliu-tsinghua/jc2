module

public import J2.Split360.Nine.Light
public import J2.Split360.Nine.Sixth

/-! # The two truncated products at a horizontal center -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


structure Near (G L H U : Plane K) (z e b : K) : Prop where
  monic : MonicY G 36
  heavy : Heavy H U b
  a : LightTerm 6 1 L e
  c : LightTerm 3 2 L e
  short : x K^48 ∣ translateX z G-L*H
  nz : e ≠ 0

theorem leading_product (h : X^k ∣ q) (p : K[X]) :
    (p*q).coeff k=p.eval 0*q.coeff k := by
  obtain ⟨g,rfl⟩ := h
  have hh (p : K[X]) : (X^k*p).coeff k=p.eval 0 := by
    rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  rw [mul_left_comm,hh,hh,eval_mul]

variable {D' : Plane K} [CharZero K]

theorem product_jet (hc : MonicY G 36) (hh : MonicY H 30)
    (ht : LightTerm m k D' e) (hd : x K^48 ∣ translateX z G-D'*H)
    (hm : 0<m) (hk : k ≤ 2) (hi : k ≤ i) (hn : i < 18) :
    Agree (3*(k+1)) ((term m 36 G i).comp (X+C z))
      (∑ j ∈ Finset.range (k+1), term m 6 D' j * term m 30 H (i-j)) := by
  rw [term_center hc.bound]
  have he : Agree 48 (term m 36 (translateX z G) i) (term m 36 (D'*H) i) := term_pad hd m 36 i
  refine (he.lower (by omega)).trans ?_
  rw [show 36=6+30 by decide,term_mul hm ht.monic hh hn]
  apply GD.Agree.of_coeff
  intro n h
  rw [finsetSum_coeff,finsetSum_coeff]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hs
  simp only [Finset.mem_range] at hj hs
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (ht.order j (by omega) (by omega)) _) _ h

theorem Near.six (h : Near G D' H U z e b) (hi : 1 ≤ i) (hn : i < 18) :
    Agree 6 ((term 6 36 G i).comp (X+C z))
      (term 6 30 H i+term 6 6 D' 1*term 6 30 H (i-1)) := by
  have ht := product_jet h.monic h.heavy.monic h.a h.short (by decide) (by decide) hi hn
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,term_zero h.a.monic,
    one_mul,zero_add] using ht

theorem Near.cube (h : Near G D' H U z e b) (hi : 2 ≤ i) (hn : i < 18) :
    Agree 9 ((term 3 36 G i).comp (X+C z))
      (term 3 30 H i+term 3 6 D' 1*term 3 30 H (i-1)+term 3 6 D' 2*term 3 30 H (i-2)) := by
  have ht := product_jet h.monic h.heavy.monic h.c h.short (by decide) (by decide) hi hn
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,term_zero h.c.monic,
    one_mul,zero_add] using ht

end J2.Split360.Nine
