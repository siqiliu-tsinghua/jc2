module

public import J2.ThreeEightyFour.TriadRay

/-! # Aligned layers propagate a fixed rate of change -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [CharZero K] [IsAlgClosed K]
variable {r : Ray K} {t : Packet K n}

structure Direction (r : Ray K) (b u : K) (f g : K[X]) (a : K) : Prop where
  scaling : r.Rate (along (Triad.base b)) a
  square : r.Rate (cubic b u f g^2) a
  odd : r.Rate (along g*cubic b u f g) a
  mixed : r.Rate (along (Triad.base b)*W b f*cubic b u f g) a
  last : r.Rate ((along (Triad.base b)*W b f)^2) a

theorem Packet.Aligned.rate (h : t.Aligned g) (hd : Direction r b u f g a) :
    r.Rate (t.expand b u f g) (n*a) := by
  induction t with
  | start c =>
    rw [Nat.cast_zero,zero_mul]
    exact r.scalar _
  | @step n t c e w l hl ih =>
    obtain ⟨hp,z,hz⟩ := h
    have h₀ := hd.square.pow n
    have h₁ := hd.scaling.mul (ih hp)
    have h₂ := (hd.square.mul h₀).C_mul c
    have h₃ := (hd.mixed.mul h₀).C_mul e
    have h₄ := (hd.odd.mul h₀).C_mul z
    have h₅ := (hd.last.mul h₀).C_mul w
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:K)*a)]
    convert (((h₁.add h₂).add h₃).add h₄).add h₅ using 1
    simp only [Packet.expand,Packet.render,hz,map_mul,along_C,← pow_mul,pow_add]
    ring

theorem Direction.stationary (hd : Direction r b u f g a) (h : t.Aligned g)
    (ht : along (base b)^n*P = t.expand b u f g)
    (he : (base b).eval r.s ≠ 0) : r.delta P = 0 := by
  have hp := h.rate hd
  rw [← ht] at hp
  have hc := hd.scaling.pow n
  unfold Ray.Rate at hp hc
  rw [Ray.delta_mul,map_mul,hc] at hp
  apply mul_left_cancel₀ (show Ray.atPair r.s r.t (along (base b)^n) ≠ 0 by
    rw [map_pow,Ray.at_along]; exact pow_ne_zero _ he)
  linear_combination hp

theorem Direction.regular (hd : r.Rate (along (base b)) (2*a))
    (hw : r.Rate (W b f) (-a)) (hg : r.Rate (along g) a) (u : K) :
    Direction r b u f g (2*a) := by
  have hh : r.Rate (along (base b)*W b f) a := by
    convert hd.mul hw using 1
    ring
  have hc : r.Rate (cubic b u f g) a := by
    rw [cubic,mul_assoc (MvPolynomial.C u)]
    apply Ray.Rate.sub _ hg
    apply Ray.Rate.add _ (hh.C_mul _)
    convert (hd.pow 2).mul (hw.pow 3) using 1
    push_cast
    ring
  rw [two_mul] at hd ⊢
  exact ⟨hd,by rw [sq]; exact hc.mul hc,hg.mul hc,hh.mul hc,by rw [sq]; exact hh.mul hh⟩

theorem Direction.singular (hd : r.Rate (along (base b)) a)
    (hw : Ray.atPair r.s r.t (W b f) = 0) (hg : g.eval r.s = 0) (u : K) :
    Direction r b u f g a := by
  have hc : Ray.atPair r.s r.t (cubic b u f g) = 0 := by simp [cubic,hw,hg]
  have hv : Ray.atPair r.s r.t (along (base b)*W b f) = 0 := by simp [hw]
  exact ⟨hd,by rw [sq]; exact r.vanish hc hc _,r.vanish (by simpa using hg) hc _,
    r.vanish hv hc _,by rw [sq]; exact r.vanish hv hv _⟩

end J2.ThreeEightyFour.Triad
