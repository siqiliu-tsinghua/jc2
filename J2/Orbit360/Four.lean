module

public import J2.Orbit360.FourSplit
public import J2.Orbit360.Twelve

/-! # The linear moment separates the two quartic points -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

theorem FourTwoFive.column (h : Face 2 5 12 5 12 P Q f J)
    (hp : Level (dir 1 1) P 24) (hq : Level (dir 1 1) Q 60)
    (hz : z ≠ 0) (h₀ : f.rootMultiplicity 0 = 2)
    (hk : f.rootMultiplicity z = 4)
    (hb : z ≠ b) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2 ∨
      f.rootMultiplicity t = 4 ∧ t = b) : False := by
  let G := y K - MvPolynomial.C b
  have hm : MonicY P 24 := ⟨hp.axis_of_level (by decide),
    Double.monic_slice (n := 2) (m := 12) (γ := 1) hp h.first h.monic h.degree⟩
  have hg : Bound (dir 1 1) G 1 :=
    (bound_y K _).sub ((bound_C _ _).mono (by decide : (0:ℤ) ≤ 1))
  obtain ⟨R,ht⟩ := table (γ := 1) (n := 61) hm (by decide) (by decide) hp
    ((hg.mul hq).mono (by decide))
  have hh (t : K) (hu : f.rootMultiplicity t = 4)
      (v : K) (hv : Value (center t P) (center t (G*Q)) 8 256 39 v) :
      v = 0 ↔ t = b := by
    have hc := four (h.chart hu (by decide)) (parent_of_order (by decide)
      h.monic.ne_zero h.first (dvd_of_eq h₀) _) hv
    simpa [G,sub_eq_zero] using hc
  apply hb
  apply (hh z hk 0 ?_).mp rfl
  refine single ht h.first h.monic h.degree hz h₀ hk (by decide) (by decide)
    (by decide) (by decide) ?_
  intro t hn hu
  rcases hl _ hn with h₁|⟨h₁,rfl⟩
  · rintro v ⟨_,_,hr,hc,he⟩
    by_contra hw
    have hsource := h.source
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at hsource
    have hs : PowerSource P (G*Q) 24 60 5 :=
      ⟨Q,60,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,hsource⟩
    have := hr.power_weight (by omega) hc (by decide : 39+2*24 < 256) (he.trans_ne hw)
      (hs.centered t) (by omega)
    omega
  rw [h₁]
  exact fun v hv => (hh _ h₁ v hv).mpr rfl

theorem track59 (g : Routed P Q H z 2 5 60 12 60 12 6 1 12 5 4 ⟨60,12,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 7) rfl rfl
  obtain ⟨h₀,hk,b,hb,hl⟩ := orders g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,hc,hp,hq⟩ := lower h h₀
  exact FourTwoFive.column hc hp hq (pow_ne_zero _ g.root_ne) h₀ hk hb hl

end J2.Orbit360
