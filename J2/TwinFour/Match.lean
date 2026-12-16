module

public import J2.TwinFour.Shared

/-! # The two first translations are opposite in the ramified coordinates -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

variable [CharZero K]

theorem compare (d₀ : Face 2 3 18 5 18 P Q f J)
    (hz : f.rootMultiplicity z = 9) (hw : f.rootMultiplicity w = 9) (hn : z ≠ w)
    (h : Site (frame z l P) (frame z l Q) a t)
    (ht : Transport (frame z l P) (frame z l Q) W J)
    (hp : entry (frame z l P) 2 17 = c*(z-w)^17)
    (hd : (border W).coeff 16 = d*(z-w)^16)
    (he : entry W 2 15 = e*(z-w)^15) :
    81*e = (91*c+342*t*(z-w))*d := by
  have hn' := sub_ne_zero.mpr hn
  have hu : entry (frame z l P) 2 17 = (z-w)^18*(c/(z-w)) := by
    rw [hp,pow_succ (z-w) 17,mul_assoc,mul_div_cancel₀ _ hn',mul_comm]
  have hx := (ht.equations d₀ hz hw hn h hu).ratio h.an
  have hf : (border (focus 3 2 16 W)).coeff 16 = (border W).coeff 16 :=
    ht.low.initial_top (a := 3) (k := 16) (by decide : 0 < 2)
  rw [hf,hd,next_coeff (m := 15) ht.low,he,pow_succ (z-w) 15] at hx
  apply mul_right_cancel₀ (pow_ne_zero 15 hn')
  have hh := div_mul_cancel₀ c hn'
  linear_combination hx + 91*d*(z-w)^15*hh

theorem match_shifts (d₀ : Mothers P Q f J w) (hW : Bound ordinary W 32)
    (h₀ : Site (frame 0 l P) (frame 0 l Q) a t)
    (h₁ : Site (frame w r P) (frame w r Q) b s)
    (t₀ : Transport (frame 0 l P) (frame 0 l Q) (frame 0 l W) J)
    (t₁ : Transport (frame w r P) (frame w r Q) (frame w r W) J)
    (hn : border W ≠ 0) : t+s = 0 := by
  have hP : Shared P (17+1) 0 l w r :=
    ⟨d₀.wn.symm,d₀.left_bound,h₀.tie.first,h₁.tie.first⟩
  have hM : Shared W (15+1) 0 l w r := ⟨d₀.wn.symm,hW,t₀.low,t₁.low⟩
  obtain ⟨c,hc,hc'⟩ := hP.next_both
  obtain ⟨e,he,he'⟩ := hM.next_both
  have hd : (border W).coeff (2*(15+1)) ≠ 0 := by
    intro hh
    apply hn
    exact hM.front.trans (by rw [hh,map_zero,zero_mul])
  have hl := compare d₀.toFace d₀.zero d₀.other d₀.wn.symm h₀ t₀ hc hM.front_both.1 he
  have hr := compare d₀.toFace d₀.other d₀.zero d₀.wn h₁ t₁ hc' hM.front_both.2 he'
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (show (342:K) ≠ 0 by norm_num) d₀.wn) hd)
  linear_combination hl-hr

structure Matched (P Q : Plane K) (f : K[X]) (J w l r a b t s : K) : Prop
    extends Mothers P Q f J w where
  atZero : Site (frame 0 l P) (frame 0 l Q) a t
  atOther : Site (frame w r P) (frame w r Q) b s
  shifts : t+s = 0

theorem Mothers.matched [IsAlgClosed K] (d : Mothers P Q f J w) :
    ∃ l r a b t s, Matched P Q f J w l r a b t s := by
  obtain ⟨l,a,t,h⟩ := d.site d.zero
  obtain ⟨r,b,s,g⟩ := d.site d.other
  obtain ⟨W,Φ,hW⟩ := d.witness
  exact ⟨l,r,a,b,t,s,d,h,g,match_shifts d hW.bound h g
    (hW.carry d d.zero h) (hW.carry d d.other g) hW.ne⟩

end J2.TwinFour
