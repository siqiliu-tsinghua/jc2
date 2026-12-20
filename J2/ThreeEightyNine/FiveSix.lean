module

public import J2.ThreeEightyNine.FiveParity
import J2.Poles.OuterClock

/-! # A sixfold point reaches slope one in the reversed pair -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {J z : K} {a b : ℕ}

namespace Six

private theorem impossible {k : ℕ} (ha : 0 < a) (hb : a < b) (hu : b ≤ 3)
    (hk : 0 < k) (hl : k < 6) (he : 2 ∣ k)
    (hd : (b:ℤ)*6-a*6 ∣ (b*2+(a:ℤ))*k) : False := by
  interval_cases b <;> interval_cases a <;> norm_num at hd <;> omega

theorem bound (h : localJac 6 9 P Q = MvPolynomial.C J*x K^17)
    (hn : J ≠ 0) (hp : Starts P 6) (hq : Starts Q 9) :
    Bound (inward 1 1) P (-6) := by
  obtain ⟨a,b,ha,hb,hle,hw,hs⟩ := slope hp (by decide) (by decide : 0 < 6)
  by_cases he : b ≤ a
  · exact weaken (u:=1) (v:=1) hw hb (by omega)
  obtain ⟨hc,ht⟩ := hs (by omega)
  have hh : J2.Split P P (front P 6 a b) 1 1 6 a b := by
    refine ⟨ht.ne,homogeneous_face _ _ _,ht,hp.front_height ha b,1,1,one_ne_zero,one_ne_zero,?_⟩
    simp
  let U := reindex (inward a b) (-((a:ℤ)*6)) 1 P
  have heq : border U = col (front P 6 a b) := hw.border_reindex 1
  have hd : (border U).natDegree = 6 := by rw [heq]; exact hh.degree hb
  have hg : Gaps b (border U) := by rw [heq]; exact Three.spacing hh hc
  have hfull (u : K) : (border U).rootMultiplicity u ≠ (border U).natDegree := by
    rw [hd]
    intro hu
    have := integer_of_full hp (by decide) ha hb hc ht hw hu
    omega
  have hf : border U ≠ 0 := by rw [heq]; exact hh.col_ne hb
  have hz := lt_of_le_of_ne (order_le_degree (border U) 0) (hfull 0)
  obtain ⟨u,_,hu,hm⟩ := hg.order_at_zero hf hz
  have h2 (z : K) : 2 ∣ (border U).rootMultiplicity z := by
    rw [heq]
    exact even h hp hq ha (by omega) hw ht z
  have h3 := Nat.mul_le_mul_left b (show 2 ≤ (border U).rootMultiplicity u from
    Nat.le_of_dvd hu (h2 u))
  have hj := inward_source hw (nonpos Q a b) h
  have hj' : localJac (↑(b*6-a*6:ℕ)) (↑(b*9:ℕ)) U (zoom a b Q) =
      MvPolynomial.C ((b:K)*J)*x K^(b*17-a*5) := by
    rw [zoom_zero,Nat.cast_sub (by omega : a*6 ≤ b*6)]
    push_cast
    rw [show (-((a:ℤ)*↑(6:ℕ))+0+a+b*↑(17:ℕ)).toNat = b*17-a*5 by omega,
      ← sub_eq_add_neg,add_zero,Int.cast_natCast] at hj
    exact hj
  obtain ⟨_,w,hpos,hdiv⟩ := outer_alternative (by omega : 0 < (border U).natDegree) hj'
    (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hn) (by omega) (by rw [hd]; omega) hfull
  rw [show (↑(b*6-a*6:ℕ):ℤ) = (b:ℤ)*6-a*6 by omega,
    show (↑(b*17-a*5:ℕ):ℤ)-((b:ℤ)*6-a*6)-↑(b*9:ℕ) = b*2+(a:ℤ) by omega] at hdiv
  have hk := lt_of_le_of_ne (order_le_degree (border U) w) (hfull w)
  exact (impossible ha (by omega) (by omega) hpos (by omega) (h2 w) hdiv).elim

theorem center_bound (h : localJac 6 9 P Q = MvPolynomial.C J*x K^17)
    (hn : J ≠ 0) (hp : (border P).natDegree = 6) (hq : border Q ≠ 0) :
    ∃ z : K, Bound (inward 1 1) (center z P) (-6) := by
  have hf : border P ≠ 0 := fun h => by rw [h,natDegree_zero] at hp; contradiction
  have hh := congrArg border h
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by decide : 17 ≠ 0),
    mul_zero,sub_eq_zero,mul_comm (derivative _)] at hh
  have hr : RowRel 6 9 (border P) (border Q) := hh
  have ho (z : K) := hr.orders (by decide) hf hq (by omega) z
  by_cases ht : ∀ z, (border P).rootMultiplicity z ≠ (border P).natDegree
  · obtain ⟨_,z,hz,hd⟩ := outer_alternative (by omega) (E:=6) (F:=9) h hn (by decide)
      (by rw [hp]; decide) ht
    have := ho z
    have := lt_of_le_of_ne (order_le_degree (border P) z) (ht z)
    omega
  push Not at ht
  obtain ⟨z,hz⟩ := ht
  refine ⟨z,bound (J:=J) ?_ hn (row_center_starts hf (hz.trans hp))
    (row_center_starts (z:=z) hq (by have := ho z; omega))⟩
  rw [center,localJac_subst_y,h]
  simp [y]

end Six

end J2.ThreeEightyNine.Eights
