module

public import J2.Triple364Axis.Fourth
public import J2.Triple364Axis.Residue19

/-! # The two cubic-cover exclusions on the 3 to 4 face of degree 364 -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

open Check.Horner Good IsLocalRing

theorem compare (hx : val x sextic = 0) (ha : angular a) (hb : angular b)
    (he : 34300*(a+b)^2 = val x posNum*(a*b)) : False := by
  obtain ⟨p,hp,hp'⟩ := ha.project
  obtain ⟨q,hq,hq'⟩ := hb.project
  have hh : 34300*(val p angNum+val q angNum)^2 = val x posNum*(val p angNum*val q angNum) := by
    rw [← hp',← hq']
    linear_combination 4089800^2*he
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 19)
  have hn : val (0 : ResidueField O) quartic4.reverse ≠ 0 := by
    norm_num [quartic4,val]
    intro hv
    rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 19] at hv
    revert hv
    decide +kernel
  obtain ⟨z,hz,hz'⟩ := reduce_root (A := O) hx (by
    norm_num [sextic,val]
    intro hv
    rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 19] at hv
    revert hv
    decide +kernel)
  obtain ⟨r,hr,hr'⟩ := reduce_root hp hn
  obtain ⟨s,hs,hs'⟩ := reduce_root hq hn
  have hd : Red O 34300 34300 := by simpa using Red.nat O 34300
  have hi := red hr angNum
  have hj := red hs angNum
  have hv := hd.mul ((hi.add hj).pow 2)
  rw [hh] at hv
  exact incompatible hz' hr' hs' (hv.unique ((red hz _).mul (hi.mul hj)))

variable [IsAlgClosed K]

theorem impossible (h : Setup P Q f L J) : False := by
  obtain ⟨a,b,c,s⟩ := h.sites
  obtain ⟨u,v,hr⟩ := h.rows_four s
  obtain ⟨l,ha,hb⟩ := h.tones s
  exact compare hr.solve.1 ha hb (relative hr l)

theorem fifth (g : Branch P Q H z 91 3 4 63 28 7 3 7 4 4) : False := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := input g (Or.inr rfl)
  exact impossible h

end J2.Triple364Axis
