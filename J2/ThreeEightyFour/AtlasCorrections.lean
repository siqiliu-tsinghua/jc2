module

public import J2.ThreeEightyFour.AtlasSweep
import J2.Local.Corrections

/-! # Three successive cancellations of the horizontal norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

def Safe (P R : Plane K) := Bound hor (localJac 16 48 P R) (-45)

theorem Safe.sub (h : Safe P R) (hs : Safe P S) (c : K) :
    Safe P (R-MvPolynomial.C c*S) := by
  unfold Safe
  rw [localJac_sub,localJac_C_mul]
  exact Bound.sub h (Bound.C_mul hs c)

structure Sweep (P Q : Plane K) (f g : K[X]) (d : K) : Prop where
  guide : Guide P f d
  mate : Layer 1 1 24 Q 12 g
  source : Bound hor (localJac 16 24 P Q) (-33)
  same : border (Q^2-P^3) = 0

theorem Sweep.norm (h : Sweep P Q f g d) : Safe P (Q^2-P^3) := by
  have hh := localJac_cancel (r := 2) (s := 3) (E := 16) (F := 24) (T := 48)
    (by decide) (by decide) 1 P Q
  norm_num at hh
  unfold Safe
  rw [hh]
  have hu : Bound hor Q (-12) := h.mate.top.bound
  simpa only [map_ofNat,show (-12:ℤ)+ -33 = -45 by decide] using (hu.mul h.source).C_mul (2:K)

theorem Sweep.product (h : Sweep P Q f g d) : Safe P (x K^8*(P*Q)) := by
  have he : localJac 16 48 P (x K^8*(P*Q)) = x K^8*(P*localJac 16 24 P Q) := by
    have hh := localJac_pad (by decide : (40:ℤ) ≤ 48) 16 P (P*Q)
    change localJac 16 48 P (x K^8*(P*Q)) = x K^8*localJac 16 (16+24) P (P*Q) at hh
    rw [hh,localJac_mul,show localJac 16 16 P P = 0 by unfold localJac; ring,zero_mul,zero_add]
  unfold Safe
  rw [he]
  have hp : Bound hor P (-8) := h.guide.lead.top.bound
  exact (((bound_x K hor).pow 8).mul (hp.mul h.source)).mono (by decide)

theorem safe_square (P : Plane K) : Safe P (x K^16*P^2) := by
  have hh := localJac_pad (by decide : (32:ℤ) ≤ 48) 16 P (P^2)
  change localJac 16 48 P (x K^16*P^2) = x K^16*localJac 16 ((2:ℕ)*(16:ℤ)) P (P^2) at hh
  unfold Safe
  rw [hh,localJac_pow,show localJac 16 16 P P = 0 by unfold localJac; ring,mul_zero,mul_zero]
  exact bound_zero _ _

theorem Sweep.last (h : Sweep P Q f g d) : Safe P (x K^24*Q) := by
  have hh := localJac_pad (by decide : (24:ℤ) ≤ 48) 16 P Q
  unfold Safe
  change localJac 16 48 P (x K^24*Q) = x K^24*localJac 16 24 P Q at hh
  rw [hh]
  exact (((bound_x K hor).pow 24).mul h.source).mono (by decide)

variable [CharZero K]

theorem Guide.cancel (h : Guide P f d) (hn : Bound hor N (A-48)) (hj : Safe P N)
    (hm : Layer 1 1 48 R A g) (he : Safe P R)
    (ha : 4 ∣ A) (hb : 10 ≤ B) (hl : A ≤ B+4) (hu : 10 < A) :
    ∃ c : K, Bound hor (N-MvPolynomial.C c*R) (B-48) ∧ Safe P (N-MvPolynomial.C c*R) := by
  obtain ⟨c,hc⟩ := h.matching hn hj hu hm (h.related hm he hu)
  exact ⟨c,h.raise hc (hj.sub he c) ha hb hl,hj.sub he c⟩

theorem Sweep.correct (h : Sweep P Q f g d) :
    ∃ a b c : K, Bound hor (Q^2-P^3-MvPolynomial.C a*(x K^8*(P*Q))-
      MvPolynomial.C b*(x K^16*P^2)-MvPolynomial.C c*(x K^24*Q)) (-38) := by
  have hl : Bound hor (Q^2-P^3) (-24) := (h.mate.top.bound.pow 2).sub
    (h.guide.lead.top.bound.pow 3)
  have hs := h.guide.start hl h.norm h.same
  have h₁ : Layer 1 1 48 (x K^8*(P*Q)) 20 (f*g) :=
    (h.guide.lead.mul h.mate).pad (by decide)
  have h₂ : Layer 1 1 48 (x K^16*P^2) 16 (f^2) := (h.guide.lead.pow 2).pad (by decide)
  have h₃ : Layer 1 1 48 (x K^24*Q) 12 g := h.mate.pad (by decide)
  obtain ⟨a,ha,hA⟩ := h.guide.cancel (B := 16) hs h.norm h₁ h.product
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,hb,hB⟩ := h.guide.cancel (B := 12) ha hA h₂ (safe_square P)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,hc,_⟩ := h.guide.cancel (B := 10) hb hB h₃ h.last
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨a,b,c,hc⟩

end J2.ThreeEightyFour.Atlas
