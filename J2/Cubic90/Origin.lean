module

public import J2.Cubic90.Axis

/-! # The axis contributes one more independent evaluation -/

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

theorem origin (h : Data90 (pull P 6) (pull Q 9) R f J)
    (hp : Bound (J2.mixed 10 3) P (↑(10*6:ℕ))) (hq : Bound (J2.mixed 10 3) Q (↑(10*9:ℕ)))
    (hr : AxisFour.Regular (border P) (border Q))
    (ho : f.rootMultiplicity 0 = 3) (hz : f.rootMultiplicity z = 8) :
    ∃ p : K[X], p.eval 0 = 0 ∧ Cell (pull P 6) (pull Q 9) 0 6 p 40 40 := by
  have hu := original hp
  have hv := original hq
  have da := AxisFour.degree (n := 2) (D₀ := 30) hp (by decide) (by decide)
    rfl h.monic.ne_zero ho h.first
  have db := AxisFour.degree (n := 3) (D₀ := 30) hq (by decide) (by decide)
    rfl h.monic.ne_zero ho h.second
  have ha := identify hp (Double.Column.starts h.first h.monic.ne_zero ho) da
  have hb := identify hq (Double.Column.starts h.second h.monic.ne_zero ho) db
  have hc : Carry (center 0 (pull P 6)) (center 0 (pull Q 9)) (pull P 6) (pull Q 9)
      0 (along 0) := by
    intro G m N i v hm hw
    simpa [center] using hw
  refine ⟨C 0+C 0*X+X^2*(0 : K[X]),by simp,?_⟩
  intro G i j v hj hi hd hw _
  obtain ⟨W,hW,c,hn,he⟩ := hd.travel (by decide) (by decide) (travel 10 1 0 0 0)
  rcases lt_or_ge i (40+10*j) with hlt|hge
  · have h₀ := hc.early hw (by decide) (by decide) (by decide) hu hv
      (d := 10*j) ⟨_,hW⟩ (by omega) (by omega)
    rw [h₀]
    simp; omega
  obtain ⟨rfl,rfl⟩ : i = 40 ∧ j = 0 := by omega
  refine ⟨fun _ => ⟨rfl,rfl⟩,fun _ hh => ?_⟩
  subst v
  obtain ⟨D,hD,hc',ht⟩ := hc.leading hw (by decide) (by decide) (by decide)
    hu hv hW rfl (by decide) (by rw [ha,da])
  rw [pow_zero,one_mul,he,ha,hb] at ht
  obtain ⟨L,hL,hl,hdiv⟩ := unscale hn hD (hc'.trans (zero_mul _)) ht
  exact signal h hp hq hr ho hz hL hl hdiv

end J2.Cubic90
