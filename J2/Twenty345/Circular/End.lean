module

public import J2.Twenty345.Circular.Rows
public import J2.Twenty345.Balance.Cell
public import J2.Twenty345.ThirdRow.End

/-! # Linking the coincident angular parameters to the obstruction in the third row -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Circular
open Polynomial Poles ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ}
    {f A U L T G : K[X]} {u c v b l g₀ k z w s₀ : K}
variable {P Q R : Plane K} {a : K → K} {J : K}
variable [CharZero K] [IsAlgClosed K]
    {o : Reverse.Bud K} {g : Reverse.Window P Q R f J 3} {a₀ t : K}

private theorem total (g : Reverse.Window P Q R f J 3)
    (hR : Reverse.Record P Q f J a) (o : Reverse.Bud K) :
    g.scale = ∑ z ∈ group f 3, (z-o.s)^3*first f a z := by
  have he : g.mean (o.Z^3) = 1 := by simpa using g.atZ o (j := 3) (i := 0) (by decide)
  have hh : (g.moment (o.Z^3)).coeff 6 = g.scale := by
    rw [show 6 = 0+6 by decide,g.coefficient,he,coeff_one_zero,mul_one]
  rw [← hh]
  apply g.toInput.read (g.read _ _) (by decide)
  intro z hz v hv
  rw [(hR.points z hz).base hv]
  simp [Reverse.Bud.Z]

theorem exterior_scale (hR : Reverse.Record P Q f J a)
    (hb : b ≠ 0) (ht : (nodes (group f 3)).comp (X+C o.s) = X^5+C b)
    (hv : ∀ z ∈ group f 3, curved f a z = -25*a₀/2*(z-o.s)^8*first f a z)
    (hm : moment (group f 3) (curved f a) 0 = -b*o.d^2*g.scale) :
    o.d^2 = -25*a₀/2 := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr hb)
  apply mul_right_cancel₀ g.unit.1
  rw [← hm,total g hR o,moment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [pow_zero,one_mul,hv z hz,show (z-o.s)^8 = (z-o.s)^5*(z-o.s)^3 by rw [← pow_add],
    (at_root ht hz).1]
  ring

theorem exclude (h : Link f s m u c A U v) (hF : Reverse.Frame g o t)
    (hR : Reverse.Record P Q f J a) (he : o.e = 0) (hg : o.g = 0)
    (hb : b ≠ 0) (ht : (nodes (group f 3)).comp (X+C o.s) = X^5+C b)
    (hl : (part s id m 1).comp (X+C o.s) = X^5+C l)
    (hG : (part s id m 0).comp (X+C o.s) = X*(X^5+C g₀))
    (hA : A = C k*(X-C o.s))
    (ha : ∀ z ∈ group f 3, A.eval z = first f a z*(derivative (nodes (group f 3))).eval z)
    (hm : moment (group f 3) (curved f a) 0 = -b*o.d^2*g.scale) : False := by
  obtain ⟨α,hα,hf⟩ := shape h o.s b hb ht hl hG
  have hK : A.comp (X+C o.s) = C k*X := by simp [hA]
  obtain ⟨a₀,_,hs,hv⟩ := parameter h ht hl hR.points ha hK
  obtain ⟨hd,h38,h33⟩ := rows g.toInput g.level hF.pair hF.static he hg hf
  apply ThirdRow.exclude g.toInput hF.quiet hf hb hα (pow_ne_zero 2 hF.pair.nz) hd h38 h33
    _ (exterior_scale hR hb ht hv hm)
  intro z hz
  rw [← hs z ((mem_group (by decide)).mpr hz)]
  exact hR.cells z hz

end J2.Twenty345.Circular
